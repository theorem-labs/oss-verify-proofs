(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterRepFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedSequenceAU LocPin0SAU LocPin0InstSAU NativeWriteSpecAU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU WriterContinuationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzWriteRun GzRunNoWf GzWriteRunNoWf GzWriteHeadModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA TrampSysStmt2SAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsNrPfAU GzAvailIdlePfAU GzWriteLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWritePfAU GzWritePf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftDexitA GzPostFoldAU GzFpKeepSAU GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA GzKeepTransAU GzBufAsanKeepAU.
Import ListNotations.
Open Scope Z_scope.

Module WK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.
Module HM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteHeadModelL.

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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation zbytesP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputOrigin.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Section WriterHeadAU.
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
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation HWBT :=
    (@WriterContinuationAU.wr_buf_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation HWDT :=
    (@WriterContinuationAU.wr_dir_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation GZWD :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation GZID :=
    (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation GZZD :=
    (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).

  Hypothesis HDW : GzWriteDSAU.GZWRITE_FRAME_AU <= GZWD.
  
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  
  Hypothesis LPOS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
    AHEAPS L RNG s LBs m -> In b LBs -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b.
  
  Hypothesis K_CL : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  
  Hypothesis K_LPF : @GzipRuntimePinAU.stack_law rc psegsAUS RATPA LOCPS.
  
  Hypothesis K_BAK : @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS
                       sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS
                       glob_shzS atraces_okS aresv_okS aclientS.
  
  Hypothesis K_SPUSH : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis K_EPUSH : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis K_AHF : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis K_RXF : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis K_SCF : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis K_RTF : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis K_GLF : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis K_SWR : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis K_EWR : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis K_TR : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis K_MO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis K_AL : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis K_CSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis K_CA : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis K_XOS : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis K_SN : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis K_EN : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis K_LPA : GzipRuntimePinAU.call_law psegsAUS apresS RATPA LOCPS.
  Hypothesis K_LPX : GzipRuntimePinAU.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis K_EZ : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  
  Hypothesis K_XB : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis K_OSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis K_OLOC : GzipRuntimePinAU.heap_law AHEAPS RATPA LOCPS.
  
  Hypothesis K_AWIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  
  Hypothesis K_FPK : GzFpKeepSAU.FPK_A AHEAPS.
  Hypothesis K_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis K_FKA : GzPostFoldAU.GZA_AHEAP_FK_APART AHEAPS.
  
  Hypothesis HIDP : 0 < GZID.
  Hypothesis HID8 : GZID mod 8 = 0.
  
  Hypothesis HINIT : @GzWriteSAU.gz_init_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                       sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
                       gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A.
  
  Hypothesis K_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis K_CH : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis K_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  
  Hypothesis HZDP : 0 < GZZD.
  Hypothesis HZD8 : GZZD mod 8 = 0.
  
  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
  
  Hypothesis HZERO : @PinnedWriteAU.gz_zero_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                       sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
                       gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.

  Definition gwhA_stmt : Prop :=
    @WriterContinuationAU.wr_head_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS
      DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A MEMCPY_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A.

  Definition gwhA_hull (buf len : Z) : Prop :=
    buf < AddrAUS.img_hi ->
    buf + len <= AddrAUS.img_hi
    /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
         (forall (LBs : list ablock) (s : Z),
            aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
         \/ (forall mm : mem, glob_shzS mm ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsAUS mm
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1).

  Lemma gwhA_bytes_same : forall (m m' : mem) (a : Z) (bs : list byte),
    Mem.bytes_at psegsAUS m a bs ->
    (forall i, (i < length bs)%nat -> m' (Mem.wa (a + Z.of_nat i)) = m (Mem.wa (a + Z.of_nat i))) ->
    Mem.bytes_at psegsAUS m' a bs.
  Proof.
    intros m m' a bs HB HS. unfold Mem.bytes_at in HB |- *. destruct HB as (A0 & A1 & A2).
    split; [exact A0 |]. split; [exact A1 |].
    intros i Hi. unfold Mem.mrd. rewrite (HS i Hi). exact (A2 i Hi).
  Qed.

  Lemma gwhA_post_bytes : forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32)
      (buf len : Z) (bs : list byte),
    cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    Z.of_nat (length bs) <= len ->
    Mem.bytes_at psegsAUS m buf bs -> Mem.bytes_at psegsAUS m' buf bs.
  Proof.
    intros D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' buf len bs Hpost HK HW HL HB.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP & _) & _).
    pose proof HB as (B0 & B1 & _).
    apply (gwhA_bytes_same m m' buf bs HB).
    intros i Hi.
    assert (Hx : buf <= buf + Z.of_nat i < buf + len) by lia.
    destruct (HK _ Hx) as (HC & HXS).
    refine (proj1 (K_CL _ _ _ m m' (buf + Z.of_nat i) AP _ HC _)).
    - lia.
    - intros [H | H]; [exact (HW _ Hx H) | exact (HXS H)].
  Qed.

  Lemma gwhA_bytes_first : forall (m : mem) (a n : Z) (l : list Z),
    Mem.bytes_at psegsAUS m a (zbytesP l) -> Mem.bytes_at psegsAUS m a (zbytesP (GzWrite_m.zfirst n l)).
  Proof.
    intros m a n l H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes, GzWrite_m.zfirst in *.
    rewrite <- (firstn_skipn (Z.to_nat n) l) in H. rewrite map_app in H.
    exact (proj1 (proj1 (Mem.bytes_at_app psegsAUS m a _ _) H)).
  Qed.

  Lemma gwhA_len_map : forall (A B : Type) (f : A -> B) (l : list A), length (map f l) = length l.
  Proof. intros A B f l. induction l as [|x l IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

  Lemma gwhA_first_len : forall (n : Z) (l : list Z), 0 <= n -> Z.of_nat (length (zbytesP (GzWrite_m.zfirst n l))) <= n.
  Proof.
    intros n l Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes, GzWrite_m.zfirst.
    rewrite gwhA_len_map. pose proof (firstn_le_length (Z.to_nat n) l) as F. lia.
  Qed.

  Lemma gwhA_inv_bytes : forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32)
      (buf len : Z) (src : list Z),
    0 <= len ->
    Mem.bytes_at psegsAUS m buf (zbytesP src) ->
    cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    Mem.bytes_at psegsAUS m buf (zbytesP (GzWrite_m.zfirst len src))
    /\ Mem.bytes_at psegsAUS m' buf (zbytesP (GzWrite_m.zfirst len src)).
  Proof.
    intros D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' buf len src H0 HB HP HK HW.
    pose proof (gwhA_bytes_first m buf len src HB) as HB1.
    split; [exact HB1 |].
    exact (gwhA_post_bytes D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' buf len _ HP HK HW
             (gwhA_first_len len src H0) HB1).
  Qed.

  Lemma gwhA_skip_cell : forall (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst),
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g -> rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))].
  Proof.
    intros m L p g Hrep. unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_cells in CL.
    pose proof CL as C1.
    match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
      apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 22 cs) (skipn 22 cs))) in C1 end.
    destruct C1 as [_ C1].
    cbn [firstn skipn cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c4
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c8] in C1.
    match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 112) in C1 by lia end.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))] _)) in C1.
    exact (proj1 C1).
  Qed.

  Lemma gwhA_len0 :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = 0 ->
      whandleA m d LBL p g ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      implMDA RNG (GzWriteSAU.gz_write_zAU RESV g buf src 0 d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf src lo B Ha0 Ha1 Ha2 HW Hpre.
    eapply GzWriteIdlePfAU.gz_write_len0_specAU; eassumption.
  Qed.

  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  Lemma gwhA_run_eq : forall {A} (m m' : GH -> SMG A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HK (ZHooksS.gs0 d) = m' HK (ZHooksS.gs0 d) ->
    implMDA RNG (liftAU m' d) st Q ms -> implMDA RNG (liftAU m d) st Q ms.
  Proof.
    intros A m m' d RNG st Q ms E H.
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m d).
    rewrite (ZliftSKitP.zliftS_gs0 (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m' d) in H.
    rewrite E. exact H.
  Qed.

  Lemma gwhA_ret : forall (A : Type) (x : A) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q (x, d) st RNG) ms -> implMDA RNG (liftAU (fun _ => ZIface.sret x) d) st Q ms.
  Proof.
    intros A x d RNG st Q ms H.
    exact (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 (fun _ => ZIface.sret x) x d st
             Q ms eq_refl H).
  Qed.

  Lemma gwhA_noinit : forall (g : gzst) (a : Z) (src : list Z) (len : Z) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    len <> 0 -> gz_size g <> 0 ->
    implMDA RNG (liftAU (fun hk => HM.wh_k1 a src len (0, g) hk) d) st Q ms ->
    implMDA RNG (GzWriteSAU.gz_write_zAU RESV g a src len d) st Q ms.
  Proof.
    intros g a src len d RNG st Q ms Hl Hs H. unfold GzWriteSAU.gz_write_zAU.
    apply (gwhA_run_eq _ (fun hk => HM.wh_k1 a src len (0, g) hk) d RNG st Q ms); [| exact H].
    cbv beta. rewrite (WK.write_k_eq HK _ _ g a src len Hl). rewrite (proj2 (Z.eqb_neq _ _) Hs). reflexivity.
  Qed.

  Lemma gwhA_init_eq : forall (g : gzst) (a : Z) (src : list Z) (len : Z) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    len <> 0 -> gz_size g = 0 ->
    implMDA RNG (liftAU (fun hk => ZIface.sbind (GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g)
                                   (fun rg => HM.wh_k1 a src len rg hk)) d) st Q ms ->
    implMDA RNG (GzWriteSAU.gz_write_zAU RESV g a src len d) st Q ms.
  Proof.
    intros g a src len d RNG st Q ms Hl Hs H. unfold GzWriteSAU.gz_write_zAU.
    apply (gwhA_run_eq _ (fun hk => ZIface.sbind (GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g)
                                      (fun rg => HM.wh_k1 a src len rg hk)) d RNG st Q ms); [| exact H].
    cbv beta. rewrite (WK.write_k_eq HK _ _ g a src len Hl). rewrite Hs. reflexivity.
  Qed.

  Lemma gwhA_k1_fail : forall (a : Z) (src : list Z) (len : Z) (g1 : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q ((0, g1), d) st RNG) ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k1 a src len (-1, g1) hk) d) st Q ms.
  Proof.
    intros a src len g1 d RNG st Q ms H.
    apply (gwhA_run_eq _ (fun _ => ZIface.sret (0, g1)) d RNG st Q ms);
      [reflexivity | exact (gwhA_ret _ (0, g1) d RNG st Q ms H)].
  Qed.

  Lemma gwhA_skip0 : forall (a : Z) (src : list Z) (len r : Z) (g1 : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    r <> -1 -> gz_skip g1 = 0 ->
    implMDA RNG (liftAU (fun hk => HM.wh_k2 a src len (0, g1) hk) d) st Q ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k1 a src len (r, g1) hk) d) st Q ms.
  Proof.
    intros a src len r g1 d RNG st Q ms Hr Hsk H.
    apply (gwhA_run_eq _ (fun hk => HM.wh_k2 a src len (0, g1) hk) d RNG st Q ms); [| exact H].
    cbv beta. unfold HM.wh_k1, WK.write_k. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr), Hsk. reflexivity.
  Qed.

  Lemma gwhA_zero_eq : forall (a : Z) (src : list Z) (len r : Z) (g1 : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    r <> -1 -> gz_skip g1 <> 0 ->
    implMDA RNG (liftAU (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                                   (fun rg => HM.wh_k2 a src len rg hk)) d) st Q ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k1 a src len (r, g1) hk) d) st Q ms.
  Proof.
    intros a src len r g1 d RNG st Q ms Hr Hsk H.
    apply (gwhA_run_eq _ (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                                      (fun rg => HM.wh_k2 a src len rg hk)) d RNG st Q ms); [| exact H].
    cbv beta. unfold HM.wh_k1, WK.write_k. cbv beta iota.
    rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.eqb_neq _ 0) Hsk). reflexivity.
  Qed.

  Lemma gwhA_k2_fail : forall (a : Z) (src : list Z) (len : Z) (g2 : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG (Q ((0, g2), d) st RNG) ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k2 a src len (-1, g2) hk) d) st Q ms.
  Proof.
    intros a src len g2 d RNG st Q ms H.
    apply (gwhA_run_eq _ (fun _ => ZIface.sret (0, g2)) d RNG st Q ms);
      [reflexivity | exact (gwhA_ret _ (0, g2) d RNG st Q ms H)].
  Qed.

  Lemma gwhA_k2_buf : forall (a : Z) (src : list Z) (len r : Z) (g : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    r <> -1 -> len < gz_size g ->
    implMDA RNG (WriterContinuationAU.wr_buf_zA RESV g src len d) st Q ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k2 a src len (r, g) hk) d) st Q ms.
  Proof.
    intros a src len r g d RNG st Q ms Hr Hlt H. unfold WriterContinuationAU.wr_buf_zA in H.
    apply (gwhA_run_eq _ (fun hk => GzWrite_m.wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                      (S (S (Z.to_nat (2 * len)))) g src len len) d RNG st Q ms); [| exact H].
    cbv beta. unfold HM.wh_k2. cbv beta iota.
    rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.ltb_lt _ _) Hlt). reflexivity.
  Qed.

  Lemma gwhA_k2_dir : forall (a : Z) (src : list Z) (len r : Z) (g : gzst) (d : DSA) (RNG : footprint) (st : PStateA)
      (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    r <> -1 -> gz_size g <= len ->
    implMDA RNG (WriterContinuationAU.wr_dir_zA RESV g a src len d) st Q ms ->
    implMDA RNG (liftAU (fun hk => HM.wh_k2 a src len (r, g) hk) d) st Q ms.
  Proof.
    intros a src len r g d RNG st Q ms Hr Hle H. unfold WriterContinuationAU.wr_dir_zA in H.
    apply (gwhA_run_eq _ (fun hk => WriterContinuationAU.wr_dir_mA hk g a src len) d RNG st Q ms); [| exact H].
    cbv beta. unfold HM.wh_k2. cbv beta iota.
    rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.ltb_ge _ _) Hle). reflexivity.
  Qed.

  Lemma gwhA_k1_runL : forall (a : Z) (src : list Z) (len : Z) (rg : Z * gzst),
    GzWriteRun.gz_wokw (snd rg) -> (fst rg = 0 \/ fst rg = -1) -> (fst rg <> -1 -> gz_size (snd rg) <> 0) ->
    0 < len < 2 ^ 31 -> len <= GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => HM.wh_k1 a src len rg hk) (gz_blks (snd rg))
      (fun _ _ => True).
  Proof.
    intros a src len [r g1] WW RR NZ LN LS BS. cbn [fst snd] in WW, RR, NZ.
    destruct RR as [-> | ->].
    - eapply GzRunNoWf.gz_runL_weaken_nowf; [apply Z.le_refl | apply Z.le_refl | intros x k _; exact I |].
      exact (GzWriteRunNoWf.write_k_runL_nowf g1 a src len (gz_blks g1) WW (NZ ltac:(discriminate)) LN LS BS
               (Permutation_refl _)).
    - unfold HM.wh_k1, WK.write_k. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
      apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact I].
  Qed.

  Lemma gwhA_k2_runL : forall (a : Z) (src : list Z) (len : Z) (x : Z * gzst),
    GzWriteRun.gz_wokw (snd x) -> (fst x = 0 \/ fst x = -1) -> (fst x <> -1 -> gz_size (snd x) <> 0) ->
    0 < len < 2 ^ 31 -> len <= GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    GzRunNoWf.gz_runL_nowf 1 1 ZHooksD.G0 (fun hk => HM.wh_k2 a src len x hk) (gz_blks (snd x)) (fun _ _ => True).
  Proof.
    intros a src len [r g1] W1 RR NZ LN LS BS. cbn [fst snd] in W1, RR, NZ |- *.
    destruct RR as [-> | ->].
    2: { unfold HM.wh_k2. cbv beta iota. rewrite Z.eqb_refl. cbv iota.
         apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | exact I]. }
    specialize (NZ ltac:(discriminate)).
    unfold HM.wh_k2. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    destruct (len <? gz_size g1) eqn:LT; cbv iota.
    - apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (GzWritePf.GzWbuf_p2.wbt len) 1);
        [intros r0; unfold GzWritePf.GzWbuf_p2.wbt; destruct (fst r0 <? len); lia |].
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := GzWritePf.GzWbuf_p2.wbt len) (j := 1);
        [lia | intros r0 k0 _; split; [lia | exact I] |].
      exact (GzWriteRunNoWf.wbuf_runLd_nowf _ g1 src len len (gz_blks g1) W1 NZ (Permutation_refl _) ltac:(lia) LS BS).
    - apply (GzCompRunNoWf.gz_runL_of_runLd_nowf (fun _ => 1) 1); [intros; lia |].
      unfold HM.wh_dir.
      eapply (GzCompRunNoWf.runLd_bind_gen_nowf GzCompRunPf.ntz 1 (fun x _ => if fst x =? -1 then 0 else 1)
                (fun x => if fst x =? -1 then 0 else 1) (fun x => if fst x =? -1 then 1 else 0) (fun _ => 1) 1)
        with (R1 := GzCompRunPf.cm_rel g1 (gz_blks g1));
        [intros x y; unfold GzCompRunPf.ntz; destruct (fst x =? -1); lia | lia | intros x; destruct (fst x =? -1); lia | |].
      { destruct (gz_avail_in g1 =? 0).
        - apply GzCompRunNoWf.runLd_ret_nowf; [unfold GzCompRunPf.ntz; cbn; lia | lia |].
          split; [exact W1|]. split; [apply Permutation_refl|].
          split; [apply GzCompRunPf.cr_of_eq; [exact (proj1 W1) | reflexivity ..] | left; split; reflexivity].
        - apply GzCompRunNoWf.comp_m_nz_nowf;
            [exact W1 | unfold GzWrite_m.ZW_NO_FLUSH; lia | exact NZ | apply Permutation_refl]. }
      intros [r2 g2] kept2 (W2 & P2' & C2 & D2). cbn [fst snd] in W2, P2', C2, D2.
      pose proof C2 as (Es2 & Ez2 & _ & _ & _ & _ & _ & _ & Er2 & _).
      destruct D2 as [(E2 & ->) | (E2 & LN2)]; subst r2.
      + split; [cbn [fst]; replace (0 =? -1) with false by reflexivity; lia|].
        unfold HM.wh_kd. cbn [fst]. replace (0 =? -1) with false by reflexivity. cbv beta iota.
        pose proof (GzWritePf.GzWdir_q2.wokr_of_wok g2 (proj1 W2)) as WR2.
        pose proof WR2 as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
        eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (n := fun _ => 1) (j := 1);
          [lia | intros r0 k0 _; split; [lia | exact I] |
           apply (GzWriteRunNoWf.wdir_runLd_nowf _ (gz_set_next_in (GpAt a) g2) src len len _)].
        * apply (GzWritePf.GzWdir_q2.wokr_frame g2); try reflexivity;
            [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR2].
        * exact (proj2 W2).
        * exists a. reflexivity.
        * lia.
        * lia.
        * exact LS.
        * exact BS.
        * change (gz_size g2 <> 0). rewrite Ez2. exact NZ.
        * exact P2'.
      + split; [cbn [fst]; rewrite Z.eqb_refl; lia|].
        unfold HM.wh_kd. cbn [fst]. rewrite Z.eqb_refl. cbv iota.
        apply GzCompRunNoWf.runLd_ret_nowf; [lia | lia | exact I].
  Qed.

  Lemma gwhA_granted_ge : forall (es : list ZHooksD.zev) (t : Z) (own granted : list N) (b : N),
    GzRunS.gz_events_ok t own granted es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2 ^ 32 ->
    In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
  Proof.
    induction es as [| e es IH]; intros t own granted b EV T0 TN HB; [destruct HB |].
    destruct e as [x r | i | x]; cbn [GzRunS.gz_events_ok GzRunS.gz_granted GzRunS.gz_ntick] in EV, HB, TN.
    - destruct EV as (EX & EV).
      assert (EM : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite EM in EV. destruct HB as [EB | HB].
      + rewrite <- EB, EX, Z2N.id by lia. lia.
      + pose proof (IH (t + 1) own (x :: granted) b EV ltac:(lia) ltac:(lia) HB). lia.
    - destruct EV as (_ & EV).
      assert (EM : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite EM in EV. pose proof (IH (t + 1) own granted b EV ltac:(lia) ltac:(lia) HB). lia.
    - destruct EV as (_ & EV). exact (IH t own granted b EV T0 TN HB).
  Qed.

  Lemma gwhA_granted_lt : forall (es : list ZHooksD.zev) (t : Z) (own granted : list N) (b : N),
    GzRunS.gz_events_ok t own granted es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2 ^ 32 ->
    In b (GzRunS.gz_granted es) -> Z.of_N b < t + Z.of_nat (GzRunS.gz_ntick es).
  Proof.
    induction es as [| e es IH]; intros t own granted b EV T0 TN HB; [destruct HB |].
    destruct e as [x r | i | x]; cbn [GzRunS.gz_events_ok GzRunS.gz_granted GzRunS.gz_ntick] in EV, HB, TN |- *.
    - destruct EV as (EX & EV).
      assert (EM : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite EM in EV. destruct HB as [EB | HB].
      + rewrite <- EB, EX, Z2N.id by lia. lia.
      + pose proof (IH (t + 1) own (x :: granted) b EV ltac:(lia) ltac:(lia) HB). lia.
    - destruct EV as (_ & EV).
      assert (EM : DslBytes.m32 (t + 1) = t + 1).
      { rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. }
      rewrite EM in EV. pose proof (IH (t + 1) own granted b EV ltac:(lia) ltac:(lia) HB). lia.
    - destruct EV as (_ & EV). exact (IH t own granted b EV T0 TN HB).
  Qed.

  Lemma gwhA_za_granted : forall (es : list ZHooksD.zev) (x : N) (req : Z),
    In (ZHooksD.ZA x req) es -> In x (GzRunS.gz_granted es).
  Proof.
    induction es as [| e es IH]; intros x req H; [destruct H |].
    destruct H as [E | H].
    - subst e. cbn [GzRunS.gz_granted]. left. reflexivity.
    - destruct e as [y r | i | y]; cbn [GzRunS.gz_granted]; [right | |]; exact (IH x req H).
  Qed.

  Lemma gwhA_zero_runLd_nowf : forall g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
    GzRunNoWf.gz_runLd_nowf GzCompRunPf.ntz 1 ZHooksD.G0
      (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
      (GzCompRunPf.zrel g (gz_blks g)).
  Proof.
    intros g WW NZ. assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
    unfold GzWrite_m.gz_zero_m. rewrite E.
    exact (GzCompRunNoWf.zero_rest_nowf g (gz_blks g) WW NZ (Permutation_refl _)).
  Qed.

  Lemma gwhA_frame0 : forall (m : mem) (a : Z) (j j2 : list byte)
      (w x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word),
    rw_cells psegsAUS m a (GzWritePfAU.gzwu_frame j w j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m a (GzWritePfAU.gzwu_frame0 (j ++ cbytes (C8 w) ++ j2) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  Proof.
    intros m a j j2 w x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 H.
    unfold rw_cells, cells_at, GzWritePfAU.gzwu_frame, GzWritePfAU.gzwu_frame0 in *.
    destruct H as ((WF & BY) & WR).
    split; [split |].
    - cbn [cells_wf cell_wf] in WF |- *. destruct WF as (L & _ & JLEN & R).
      split; [rewrite !length_app, (cbytes_length (C8 w) I), L, JLEN; reflexivity | exact R].
    - cbn [cells_bytes] in BY |- *. rewrite <- !app_assoc. exact BY.
    - exact WR.
  Qed.

  Lemma gwhA_fp_blk : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3) (m : mem) (a : Z),
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g -> GzStateBlkA.gz_in_heapA L g LBs -> GzStateBlkA.gzfpA L p g a ->
    exists k : ablk3, In k LBs /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros L p g LBs m a Hrep (ND & HIN & INJ) HX.
    unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HX as [HX | (b & k0 & Hb & _ & Hk0 & HR0)].
    - destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k1 & Hk1 & Hin1).
      rewrite Hk in Hk1. injection Hk1 as <-.
      exists k. split; [exact Hin1 | lia].
    - destruct (HIN b Hb) as (k2 & Hk2 & Hin2). rewrite Hk0 in Hk2. injection Hk2 as <-.
      exists k0. split; [exact Hin2 | exact HR0].
  Qed.

  Lemma gwhA_impl_evt : forall (A : Type) (RNG : footprint) (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) (ms : machine_state),
    ExecF.evtF psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q P ms H K.
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H |].
    intros ms' HP. exact (K ms' HP).
  Qed.

  Lemma gwhA_chg : forall (lo l h : Z) (m m' : mem), lo <= l ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(l, h)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> GzCallAU.gz_stk_chgA psegsAUS lo h m m'.
  Proof. intros lo l h m m' Hl MU WM. split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. Qed.

  Lemma gwhA_stk_up : forall (m : mem) (lo sp : Z) (cs : list cell),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo (sp - 160) -> rw_cells psegsAUS m (sp - 160) cs ->
    lo <= sp - 160 -> Z.of_nat (cells_size cs) = 160 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo sp.
  Proof.
    intros m lo sp cs ST FR LE SZ.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAUS m lo (sp - 160) cs ST FR LE) as S.
    rewrite SZ in S. replace (sp - 160 + 160) with sp in S by lia. exact S.
  Qed.

  Lemma gwhA_bak : forall (sp tp : word) (AL : alayout) (RNG RNG1 : footprint) (LB LBL LBL1 : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m mE : mem) (st1 : PStateA) (d1 : DSA) (fc1 : bv 32) (buf len : Z)
      (TICKS : Z) (ra : word) (st : PStateA) (d : DSA) (fc : bv 32),
    call_preA GZWD TICKS AL RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= len ->
    cpostA GZWD sp tp AL RNG LB LBL FK X lo m st1 d1 mE LBL1 fc1 B RNG1 ->
    str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
    gwhA_hull buf len ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    (forall a, X a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a 1) ->
    TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA mE RNG1 buf len.
  Proof.
    intros sp tp AL RNG RNG1 LB LBL LBL1 FK X lo B m mE st1 d1 fc1 buf len TICKS ra st d fc Hpre HL0 CPOST HKEPT HHULL HWIN
           HAM HBA.
    assert (D0 : 0 <= GZWD) by (pose proof HDW as HK; unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK; lia).
    exact (K_BAK GZWD TICKS AL RNG RNG1 m mE st st1 d d1 LB LBL LBL1 FK ra sp tp fc fc1 lo B X buf len
             Hpre D0 HL0 CPOST HKEPT HHULL HWIN HAM HBA).
  Qed.

  Lemma gwhA_fp_amem : forall (AL : alayout) (RNG : footprint) (s : astateA) (m : mem) (LB LBL : list ablk3)
      (FK : list ablock) (d : DSA) (p : Z) (g : gzst),
    AHEAPS AL RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g a ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a 1.
  Proof.
    intros AL RNG s m LB LBL FK d p g AH Hrep HIH a HX.
    destruct (gwhA_fp_blk _ p g (LB ++ LBL) m a Hrep HIH HX) as (k & Hin & HR).
    assert (Hin' : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    destruct (K_AWIN AL RNG s _ m k a 1 AH Hin' ltac:(lia) ltac:(lia) ltac:(lia)) as (AW & _).
    destruct AW as (AM & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in AM |- *. lia.
  Qed.

  Lemma gwhA_path_nocall :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      HWBT -> HWDT -> GzipInputOrigin.permitted (Layout.al_fake AL) (Layout.al_fake AL+Fake.FAKESZ) buf len ->
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 < len < 2 ^ 31 -> 0 < buf ->
      whandleA m d LBL p g ->
      gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
      Mem.bytes_at psegsAUS m buf (zbytesP src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
      gwhA_hull buf len ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x) ->
      lpinA m tp ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      gz_size g <> 0 -> gz_skip g = 0 ->
      implMDA RNG (GzWriteSAU.gz_write_zAU RESV g buf src len d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL HB0 HWH HPOS HBY HLS HSRC HKEPT HHULL
           HBA HWIN HPIN Hpre Hsz Hsk.
    
    apply (gwhA_noinit g buf src len d RNG st _ _ ltac:(lia) Hsz).
    apply (gwhA_skip0 buf src len 0 g d RNG st _ _ ltac:(lia) Hsk).
    
    pose proof HWH as (HM & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (_ & CSZ & BK & RG & _).
    assert (P0 : 0 < p) by (eapply GzWriteIdlePfAU.gzwi_handle_posA; eassumption).
    assert (SZR : 0 <= gz_size g < 2 ^ 31).
    { unfold gz_ranges in RG. destruct RG as (_ & _ & _ & _ & RS4 & _). unfold gz_u32 in RS4.
      pose proof (proj1 (proj1 HWI)) as WOK. unfold GzWrite_m.gz_wok in WOK.
      destruct WOK as (_ & W2 & W3 & _ & _ & _ & _ & _ & _ & WS).
      destruct (Z.eq_dec (gz_size g) 0) as [E | E]; [lia |].
      assert (EW : gz_size g = gz_want g) by first [ exact (proj1 (WS E)) | exact (proj1 (proj1 WS E)) ].
      lia. }
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSAU.GZWRITE_TICKS_AU 160 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    pose proof Hpre as [_ (XTP & _)]. subst tp.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a2 len Ha2) as E2. subst a2.
    match goal with |- implMDA _ _ _ ?QQ _ => set (Q := QQ) end.
    replace sp with (Z_to_bv 64 (bv_unsigned sp)) at 1 by apply Z_to_bv_bv_unsigned.
    set (PI := fun ms' => implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                                         (fun hk => HM.wh_k2 buf src len (0, g) hk) d) st Q ms').
    apply (gwhA_impl_evt _ RNG _ st Q PI); [| intros ms' H; exact H].
    apply (GzWritePfAU.gzwu_headAU RNG PI p buf len (gz_size g) (bv_unsigned sp) lo m F fc
             ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             MI ST G1 G2 G3 G4 RIMG RSTK P0 CSZ SZR ltac:(lia) SB BK FB APART).
    - intros L0. lia.
    - intros _ S0. exact (False_ind _ (Hsz S0)).
    - intros _ _ m1 j j2 y10 MU WM MI1 ST1 FR1.
      assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m m1)
        by exact (gwhA_chg lo (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ltac:(lia) MU WM).
      destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m1 _ p g (LB ++ LBL) lo (bv_unsigned sp)
                  Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep1 & HWI1).
      pose proof (gwhA_skip_cell m1 _ p g Hrep1) as CSK1. rewrite Hsk in CSK1.
      destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m1 _ p g Hrep1) as (_ & CSZ1 & BK1 & _ & _).
      apply (GzWritePfAU.gzwu_p140AU RNG PI p 0 (bv_unsigned sp) m1 F fc ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 y10
               (Z_to_bv 64 buf) (Z_to_bv 64 len) a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 40)) s3 (Z_to_bv 64 buf) s6 s7 s8 s9 s10
               (Z_to_bv 64 len) t3 t4 t5 t6 RIMG P0 BK1 FB CSK1 ltac:(lia)).
      2: { intros S0. exact (False_ind _ (S0 eq_refl)). }
      intros _ y10' y11'.
      apply (GzWritePf2AU.gzwu_p184AU RNG PI p len (gz_size g) (bv_unsigned sp) m1 F fc j j2
               ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 y10' y11' (Z_to_bv 64 len) a3 a4 a5 a6 a7 s3 (Z_to_bv 64 buf)
               s6 s7 s8 s9 s10 t3 t4 t5 t6 RIMG RSTK MI1 G3 G4 P0 BK1 FB APART FR1 CSZ1 SZR ltac:(lia)).
      + 
        intros HGE y10''. apply ExecF.evtF_done. unfold PI.
        apply (gwhA_k2_dir buf src len 0 g d RNG st Q _ ltac:(lia) HGE).
        assert (STK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m1 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m1 lo (bv_unsigned sp) _ ST1 FR1 ltac:(lia)); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                          (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) lo m st d m1 LBL fc B RNG)
          by (eapply GzDpostSeqAU.gz_call_post_frameA; eassumption).
        pose proof CPOST as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG LB LBL LBL FK _ lo B m m1 st d fc buf len src
                      ltac:(lia) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA1 : TrampSysStmt2SAU.buf_asanA m1 RNG buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG LB LBL LBL FK _ lo B m m1 st d fc buf len _ _ _ _ _ Hpre ltac:(lia) CPOST HKEPT HHULL HWIN
                      (gwhA_fp_amem AL RNG _ m LB LBL FK d p g (proj1 (proj1 Hpre)) Hrep HIH2) HBA).
        eapply (HWD ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                 buf len src lo B m1 RNG st d LBL g fc j j2); [| exact HGE | exact origin | exact FR1].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI1 |]. split; [exact ST1 |].
        split; [exact CPOST |].
        split; [intros x e Hx; left; exact Hx |].
        split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk) |].
        split; [exact (conj HM (conj Hrep1 (conj HH (conj (HWI1 HWI) HIH)))) |].
        split; [exact Hsz |].
        split; [exact (K_LPF m m1 lo (bv_unsigned sp) HPIN HA CHG) |].
        split; [unfold GzWriteSAU.GZ_RUN_TICKS_AU; lia |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA1 |]. split; [exact HWIN |]. split; [exact HWIN |].
        split; [exact HPOS | split; [exact HHULL | split; [exact HWH |]]].
        split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [intros b Hb; left; exact Hb | exact HBA]]]].
      + 
        intros HLT m2 w0 w8 y10'' y11'' MU2 WM2 MI2 BK2 FR2. apply ExecF.evtF_done. unfold PI.
        apply (gwhA_k2_buf buf src len 0 g d RNG st Q _ ltac:(lia) HLT).
        assert (CHG2 : GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m1 m2)
          by exact (gwhA_chg (bv_unsigned sp - 160) (bv_unsigned sp - 160) (bv_unsigned sp) m1 m2 ltac:(lia) MU2 WM2).
        assert (CHG02 : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m m2).
        { split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans psegsAUS m m1 m2 WM WM2) |].
          intros x Hx. rewrite (proj2 CHG2 x ltac:(lia)). exact (proj2 CHG x Hx). }
        assert (ST2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m2 lo (bv_unsigned sp - 160))
          by (eapply GzDpostSeqAU.chg_stk_belowA; [exact CHG2 | exact ST1 | lia]).
        destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp)
                    Hrep HIH2 HB HP0 HPB HA CHG02) as (Hrep2 & HWI2).
        assert (STK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m2 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m2 lo (bv_unsigned sp) _ ST2 FR2 ltac:(lia)); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                          (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) lo m st d m2 LBL fc B RNG)
          by (eapply GzDpostSeqAU.gz_call_post_frameA; eassumption).
        pose proof CPOST as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG LB LBL LBL FK _ lo B m m2 st d fc buf len src
                      ltac:(lia) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA2 : TrampSysStmt2SAU.buf_asanA m2 RNG buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG LB LBL LBL FK _ lo B m m2 st d fc buf len _ _ _ _ _ Hpre ltac:(lia) CPOST HKEPT HHULL HWIN
                      (gwhA_fp_amem AL RNG _ m LB LBL FK d p g (proj1 (proj1 Hpre)) Hrep HIH2) HBA).
        eapply (HWB ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                 buf len src lo B m2 RNG st d LBL g fc w0 w8); [| exact HLT | exact FR2].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI2 |]. split; [exact ST2 |].
        split; [exact CPOST |].
        split; [intros x e Hx; left; exact Hx |].
        split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk) |].
        split; [exact (conj HM (conj Hrep2 (conj HH (conj (HWI2 HWI) HIH)))) |].
        split; [exact Hsz |].
        split; [exact (K_LPF m m2 lo (bv_unsigned sp) HPIN HA CHG02) |].
        split; [unfold GzWriteSAU.GZ_RUN_TICKS_AU; lia |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA2 |]. split; [exact HWIN |]. split; [exact HWIN |].
        split; [exact HPOS | split; [exact HHULL | split; [exact HWH |]]].
        split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [intros b Hb; left; exact Hb | exact HBA]]]].
  Qed.

  Lemma gwhA_zero_step :
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (AL : alayout)
           (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z) (m1 : mem) (j j2 : list byte) (ra1 : word)
           (m2 : mem) (RNG1 : footprint) (st1 : PStateA) (d1 : DSA) (LBL1 : list ablk3) (g1 : gzst) (fc1 : bv 32)
           (r0 : Z) (F1 : bvmap 5 word) (t0 t1 t2 y11 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      HWBT -> HWDT -> GzipInputOrigin.permitted (Layout.al_fake AL) (Layout.al_fake AL+Fake.FAKESZ) buf len ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp (Z_to_bv 64 RATPA) fc lo B ->
      lpinA m (Z_to_bv 64 RATPA) ->
      0 < len < 2 ^ 31 -> 0 < buf -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      Mem.bytes_at psegsAUS m buf (zbytesP src) ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp (Z_to_bv 64 RATPA) buf len ->
      gwhA_hull buf len ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x) ->
      whandleA m d LBL p g -> bv_unsigned (Z_to_bv 64 p) = p ->
      GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ->
      call_preA (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m1 st d LB LBL FK ra1
        (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B ->
      lpinA m1 (Z_to_bv 64 RATPA) ->
      cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) lo m1 st1 d1 m2 LBL1 fc1 B RNG1 ->
      GzCallAU.gz_bkeepA d d1 LBL (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) ->
      GzCallAU.gz_lkeepA d d1 LBL LBL1 ->
      whandleA m2 d1 LBL1 p g1 -> gz_size g1 <> 0 -> gz_skip g1 <> 0 -> r0 <> -1 ->
      rw_cells psegsAUS m2 (bv_unsigned sp - 160)
        (GzWritePfAU.gzwu_frame j (Z_to_bv 64 (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
      DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7 ->
      DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
      gz_self g1 = gz_self g ->
      (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
      gz_pos g1 + gz_skip g1 + gz_have g1 + len <= GZ_OFF_MAX ->
      implMDA RNG1 (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                      (fun hk => HM.wh_k1 buf src len (r0, g1) hk) d1) st1
        (w_postA GZWD whandleA ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m
           RNG g d)
        (GzWritePfAU.gzwu_any (Z_to_bv 64 GzWritePfAU.GZWU_176) (bv_unsigned sp) gp (Z_to_bv 64 RATPA) t0 t1 t2 s0
           (Z_to_bv 64 p) (Z_to_bv 64 p) y11 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 40)) s3 (Z_to_bv 64 SHB) (Z_to_bv 64 buf) s6 s7 s8 s9 s10 (Z_to_bv 64 len) t3 t4 t5 t6 F1 AddrAUS.f_gz_zero fc1 m2).
  Proof.
    intros ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src lo B m1 j j2 ra1
           m2 RNG1 st1 d1 LBL1 g1 fc1 r0 F1 t0 t1 t2 y11 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
           HWB HWD origin Hpre HPIN HL HB0 HLS HSRC HBY HKEPT HHULL HBA HWIN HWH HP CHG1 Hpre1k PIN1 CPr BK1 LK1 HW1 NZ1 SK1 Hr0 FR2
           TK1 DS1 DC1 SELF1 NEW1 POS1.
    
    apply (gwhA_zero_eq buf src len r0 g1 d1 RNG1 st1 _ _ Hr0 SK1).
    
    pose proof HWH as (HM & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    assert (P0 : 0 < p)
      by (eapply GzWriteIdlePfAU.gzwi_handle_posA; first [exact Hpre | exact Hrep | exact HIH2 | eassumption]).
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSAU.GZWRITE_TICKS_AU 160 AL RNG m st d LB LBL FK ra sp (Z_to_bv 64 RATPA) fc lo B p g
                ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HK MEMCPY_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 src; lia | lia])) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    pose proof Hpre as [(AH0 & LR0 & ND0 & _ & _ & _ & _ & _ & PG0 & _)
                        (_ & _ & _ & _ & _ & _ & _ & XAN0 & XTK & _ & XIDS & XTOP & _)].
    destruct GzWriteSAU.ticks_values_AU as (ETZ & ETW & _).
    rewrite ETW in XTK.
    set (X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) in *.
    match goal with |- implMDA _ _ _ ?QQ _ => set (Q := QQ) end.
    assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
      by (apply unsigned_lit; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 G3 GZERROR_DEPTH_A HA HIDP HZDP MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 lo rc sp src; lia | lia])).
    assert (SP8 : (bv_unsigned sp - 160) mod 8 = 0) by (clear - G2; Z.div_mod_to_equations; (first [clear - G2 H H0 H4 q q0 r r0 sp; lia | lia])).
    assert (SPZ8 : (bv_unsigned sp - 160 - GZZD) mod 8 = 0) by (clear - G2 HZD8; Z.div_mod_to_equations; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G2 GZERROR_DEPTH_A H H0 H4 H9 HZD8 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A q q0 q1 r r0 r1 sp; lia | lia])).
    assert (RA168 : 0 <= GzWritePfAU.GZWU_176 < 2 ^ 64 /\ GzWritePfAU.GZWU_176 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    assert (RAEV : bv_unsigned (Z_to_bv 64 GzWritePfAU.GZWU_176) mod 2 = 0) by (vm_compute; reflexivity).
    assert (DZ : GZZD <= GZWD - 160) by (unfold GzWriteSAU.GZWRITE_DEPTH_AU, GzWriteDSAU.GZWRITE_FRAME_AU; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HZD8 HZDP MEMCPY_DEPTH_A MEMSET_DEPTH_A RA168 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 lo p rc sp src; lia | lia])).
    assert (DKP : 0 < GZWD - 160) by (first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP MEMCPY_DEPTH_A MEMSET_DEPTH_A RA168 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 lo p rc sp src; lia | lia]).
    
    assert (XBLK : forall x, X x -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
              /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros x HX. destruct (gwhA_fp_blk _ p g (LB ++ LBL) m x Hrep HIH2 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (XSHD : forall x, 0 <= x < 2 ^ 47 -> ~ X (shadow_of x)).
    { intros x Hx HX. destruct (XBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k x AH0 Hin Hx HR). }
    assert (XLOC : forall x, GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) x -> ~ X x).
    { intros x Hx HX. destruct (XBLK x HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallAU.to_ablockS k) x AH0 Hin HR Hx). }
    
    pose proof HW1 as (HM1 & Hrep1 & HH1 & HWI1 & HIH1).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
    pose proof CPr as ((_ & _ & _ & _ & AH1 & LR1 & _ & _ & _ & _ & KP1 & _) & _ & ND1 & _).
    set (Xz := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) p g1).
    assert (ZBLK : forall x, Xz x -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL1 FK)
              /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros x HX. destruct (gwhA_fp_blk _ p g1 (LB ++ LBL1) m2 x Hrep1 HIH12 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (ZSHD : forall x, 0 <= x < 2 ^ 47 -> ~ Xz (shadow_of x)).
    { intros x Hx HX. destruct (ZBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k x AH1 Hin Hx HR). }
    assert (ZSTK : forall x, lo <= x -> ~ Xz x).
    { intros x Hx HX. destruct (ZBLK x HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH1 Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. lia. }
    
    assert (IMG0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
      by (vm_compute; intros HC; discriminate HC).
    assert (AN1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A d d1 g g1 rc sp src; lia | lia]).
    assert (AN2 : DState.d_alloc_n d1 + GzWriteSAU.GZZERO_TICKS_AU < 2 ^ 31) by (rewrite ETZ; (first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA168 SELF1 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A XTK d d1 g g1 lo p rc sp src; lia | lia])).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU GZZD GzWriteSAU.GZZERO_TICKS_AU AL RNG RNG1 m1 st d
                LB LBL FK ra1 (Z_to_bv 64 GzWritePfAU.GZWU_176)
                (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B X st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CPr XLOC ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HZDP MEMCPY_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 rc sp src; lia | lia])) RAEV DS1 DC1 AN1 AN2)
      as (Hprez & PIN2).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU (GZWD - 160) GzWriteSAU.GZZERO_TICKS_AU AL RNG RNG1 m1 st d
                LB LBL FK ra1 (Z_to_bv 64 GzWritePfAU.GZWU_176)
                (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B X st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CPr XLOC ltac:((first [clear - DEFL_DEPTH_A DKP ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMCPY_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 rc sp src; lia | lia])) RAEV DS1 DC1 AN1 AN2)
      as (Hpre2k & _).
    
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m2 _ p g1 Hrep1) as (_ & _ & _ & RG1 & _).
    pose proof RG1 as RG1'. unfold gz_ranges in RG1'.
    destruct RG1' as (U1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PB1).
    assert (SKP : 0 < gz_skip g1) by (unfold gz_posbound in PB1; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 SELF1 SK1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g g1 rc sp src; lia | lia])).
    pose proof (HZERO (Z_to_bv 64 GzWritePfAU.GZWU_176) (Z_to_bv 64 (bv_unsigned sp - 160)) gp (Z_to_bv 64 RATPA)
                  t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 p) y11 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 (p + 40)) s3 (Z_to_bv 64 SHB) (Z_to_bv 64 buf) s6 s7 s8 s9 s10 (Z_to_bv 64 len)
                  t3 t4 t5 t6 F1 fc1 m2 AL RNG1 st1 d1 LB LBL1 FK p g1 lo B
                  HP HW1 SKP ltac:(change (gz_pos g1 + gz_skip g1 + gz_have g1 <= GZ_OFF_MAX); lia) (fun E => False_ind _ (NZ1 E)) PIN2 Hprez) as HGz.
    unfold GzWriteSAU.gz_zero_zAU in HGz.
    pose proof (proj1 HWI1) as WW1.
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))).
    { pose proof Hprez as [(_ & _ & _ & _ & _ & SP6 & _) _].
      destruct (L1 _ _ _ _ _ _ SP6) as (SC & _ & _). exact (H_SYSWF _ _ SC). }
    destruct (HM.wh_runLd_at GzCompRunPf.ntz 1
                (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                (gz_blks g1) (GzCompRunPf.zrel_pb g1 (gz_blks g1)) d1 (HM.wh_zero_runLd g1 WW1 NZ1) SW1)
      as (rz & gh2 & es & ERUN & ELOG & _ & _ & EVOK & ETK & ENT & _ & HZR).
    pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNG1 (Z * gzst) ZHooksD.G0
                  (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) d1 rz gh2 st1 _ _
                  ERUN HGz) as HGz1.
    pose proof (ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNG1 (Z * gzst) ZHooksD.G0
                  (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) d1 rz gh2 st1 _ _
                  ERUN HGz1) as HGz2.
    unfold GzWritePfAU.gzwu_any.
    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD RESV) ModelA.afreeD RNG1 (Z * gzst) (Z * gzst) ZHooksD.G0
              (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
              (fun rg0 hk => HM.wh_k2 buf src len rg0 hk)
              d1 1 1 1 1 (gz_blks g1) (GzCompRunPf.zrel g1 (gz_blks g1)) (fun rg0 => gz_blks (snd rg0))
              (fun _ _ _ => True)).
    { apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntz 1);
        [intros r0'; pose proof (GzCompRunPf.ntz_le1 r0'); (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A H MEMSET_DEPTH_A SELF1 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 r0' rc sp src; lia | lia]) | exact (gwhA_zero_runLd_nowf g1 WW1 NZ1)]. }
    { intros [r2' g2'] kept (W2 & _ & _ & ES2 & _ & _ & D2). cbn [fst snd] in W2, ES2, D2.
      apply gwhA_k2_runL; [exact W2 | cbn [fst]; destruct D2 as [(E & _) | (E & _)]; (first [clear - DEFL_DEPTH_A DZ E ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA168 SELF1 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo p r2' rc sp src; lia | lia])
                          | cbn [fst snd]; intros _; rewrite ES2; exact NZ1 | exact HL | exact HLS | exact HSRC]. }
    { intros rg0. apply HM.wh_k2_lfr. }
    { exact HGz2. }
    intros rg0 d2 st2 RNG2 ms2 ((HQ2 & EA & DS2 & DC2 & DA2) & TBL). cbn [fst snd] in EA, DS2, DC2, DA2, TBL.
    subst rg0.
    destruct rz as [r2 g2].
    unfold GzWriteSAU.gz_w_postAU in HQ2. cbv beta iota in HQ2.
    destruct HQ2 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc2 & m3 & LBL2
                     & -> & CPz & BKz & LKz & HW3).
    destruct HZR as ((WW2 & PERM2 & SELF2 & ESZ2 & _ & _ & DR2) & PBz & EHAV2).
    cbn [fst snd] in WW2, PERM2, SELF2, ESZ2, DR2, PBz, EHAV2.
    assert (NT2 : Z.of_nat (GzRunS.gz_ntick es) <= 1) by (pose proof (GzCompRunPf.ntz_le1 (r2, g2)); (first [clear - DEFL_DEPTH_A DZ ENT ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A H HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo p r2 rc sp src; lia | lia])).
    assert (TK2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite DA2, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; (first [clear - AN1 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XAN0 XTK d d1 es g g1 g2 lo p rc sp src; lia | lia]). }
    
    assert (CPzk : cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 LB LBL1 FK Xz
                     lo m2 st2 d2 m3 LBL2 fc2 B RNG2).
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
               (GZWD - 160) GZZD (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
               Xz lo B m2 m3 st2 d2 fc2).
      - exact HZDP.
      - exact DZ.
      - rewrite SPKV. exact SPZ8.
      - rewrite SPKV. unfold GzCallAU.GZA_PAGE in PG0. lia.
      - rewrite SPKV. lia.
      - reflexivity.
      - intros HLT. destruct Hpre2k as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ2 & SW2 & _) _].
        rewrite SPKV in SZ2, SW2 |- *.
        apply (GzDpostSeqAU.shok_sub psegsAUS m2 (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160)
                 (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160 - GZZD) (conj SZ2 SW2));
          clear - HLT LD G1 G5 DZ HZDP; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G5 GZERROR_DEPTH_A HLT HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo sp; lia | lia]).
      - exact CPz.
      - intros x Hx. rewrite SPKV in Hx. apply ZSHD. clear - Hx LD G3 G5 HZDP. lia. }
    pose proof (GzDpostSeqAU.gz_call_post_transA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS K_TR K_MO K_AL
                  (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG RNG1 RNG2 LB LBL LBL1 LBL2
                  FK X Xz lo B m1 m2 m3 st1 st2 d1 d2 fc1 fc2 CPr CPzk) as CPT.
    assert (HY0 : forall a, Xz a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 160) a).
    { intros a Ha.
      exact (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d d1 LB LBL LBL1 FK
               m m2 p g g1 X X (bv_unsigned sp - 160) AH0 AH1 LR0 ND0 LR1 ND1 KP1 BK1 XIDS SELF1 NEW1
               (fun x0 H => H) (fun x0 H => H) ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo p rc sp src; lia | lia])) a Ha). }
    assert (HY : forall a, Xz a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK)
                                            (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160))) a)
      by (rewrite SPKV; exact HY0).
    pose proof (GzPostFoldAU.gz_call_post_foldA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_NONCL K_CH
                  (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK X Xz lo m1 st2
                  d2 m3 LBL2 fc2 B RNG2 CPT HY) as CPc.
    
    assert (BKc : GzCallAU.gz_bkeepA d d2 LBL X).
    { apply (GzPostFoldAU.gz_bkeep_foldA aclientS K_CH d d2 LB LBL FK X Xz (bv_unsigned sp - 160)); [| exact HY0].
      apply (GzKeepTransAU.gz_bkeep_transA d d1 d2 LBL LBL1 X Xz (fun a => X a \/ Xz a) BK1 BKz KP1);
        intros a H; [left | right]; exact H. }
    assert (LKc : GzCallAU.gz_lkeepA d d2 LBL LBL2).
    { apply (GzKeepTransAU.gz_lkeep_transA AHEAPS K_IDEQ d d1 d2 LBL LBL1 LBL2 LB FK AL RNG1 _ m2 LK1 LKz LR0 LR1 AH1).
      apply (GzKeepTransAU.gz_mid_lookupA d d1 d2 (ZHooksS.gs_log gh2) (DState.d_alloc_n d) (DState.d_alloc_n d1)
               (DState.d_alloc_n d1 + 1) XIDS ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 d d1 es g g1 g2 rc sp src; lia | lia])) ND1 TBL).
      intros x req Hx. rewrite ELOG in Hx. apply (proj2 (in_rev es _)) in Hx.
      pose proof (gwhA_za_granted es x req Hx) as HG0.
      pose proof (gwhA_granted_ge es (DState.d_alloc_n d1) (gz_blks g1) [] x EVOK ltac:((first [clear - AN1 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XAN0 d d1 es g g1 g2 lo p rc sp src; lia | lia])) ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XTK d d1 es g g1 g2 lo rc sp src; lia | lia])) HG0).
      pose proof (gwhA_granted_lt es (DState.d_alloc_n d1) (gz_blks g1) [] x EVOK ltac:((first [clear - AN1 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XAN0 d d1 es g g1 g2 lo p rc sp src x; lia | lia])) ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XTK d d1 es g g1 g2 lo rc sp src x; lia | lia])) HG0).
      lia. }
    
    assert (NEW2 : forall b, In b (gz_blks g2) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb.
      destruct (GzRunFacts.gz_kept_incl es (gz_blks g1) b (Permutation_in _ PERM2 Hb)) as [HO | HG0].
      - exact (NEW1 b HO).
      - right.
        pose proof (gwhA_granted_ge es (DState.d_alloc_n d1) (gz_blks g1) [] b EVOK ltac:((first [clear - AN1 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XAN0 d d1 es g g1 g2 lo p rc sp src; lia | lia])) ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 PB1 PBz RA168 SELF1 SELF2 SK1 SKP STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XTK d d1 es g g1 g2 lo rc sp src; lia | lia])) HG0). lia. }
    assert (SELF2' : gz_self g2 = gz_self g) by (rewrite SELF2; exact SELF1).
    assert (POS2 : gz_pos g2 + gz_skip g2 + gz_have g2 + len <= GZ_OFF_MAX).
    { destruct (PBz PB1 U1) as (_ & _ & Es). unfold GzBoundS.gz_sum in Es. lia. }
    
    assert (AN3 : DState.d_alloc_n d <= DState.d_alloc_n d2) by (first [clear - AN1 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A TK2 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 d d1 d2 es g g1 g2 lo p rc sp src; lia | lia]).
    assert (AN4 : DState.d_alloc_n d2 + GzWriteSAU.GZZERO_TICKS_AU < 2 ^ 31) by (rewrite ETZ; (first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 PB1 PBz RA168 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A TK1 TK2 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XTK d d1 d2 es g g1 g2 lo p rc sp src; lia | lia])).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU (GZWD - 160) GzWriteSAU.GZZERO_TICKS_AU AL RNG RNG2 m1 st d
                LB LBL FK ra1 (Z_to_bv 64 GzWritePfAU.GZWU_176)
                (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B X st2 d2 m3 LBL2 fc2
                Hpre1k PIN1 CPc XLOC ltac:((first [clear - DEFL_DEPTH_A DKP ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 rc sp src; lia | lia])) RAEV ltac:(rewrite DS2; exact DS1) ltac:(rewrite DC2; exact DC1) AN3 AN4)
      as (Hpre3 & PIN3).
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp - 160)
                    (GzWritePfAU.gzwu_frame j (Z_to_bv 64 (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (DrvAgree.rw_cells_magree psegsAUS (fun a => bv_unsigned sp - 160 <= a < bv_unsigned sp) m2 m3 _ _);
        [| exact FR2 |].
      - intros x RA Hx.
        apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG1 RNG2 LB LBL1 LBL2 FK
                 Xz lo B m2 m3 st2 d2 fc2 x CPzk).
        + rewrite SPKV. clear - Hx. lia.
        + clear - Hx G3. lia.
        + apply ZSTK. clear - Hx G1. lia.
        + intros HXS. pose proof (K_XB x HXS) as HXB. clear - Hx G1 HA HXB. lia.
      - intros x Hx.
        change (Z.of_nat (cells_size (GzWritePfAU.gzwu_frame j (Z_to_bv 64 (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11))) with 160 in Hx. lia. }
    destruct HW3 as (HM3 & Hrep3 & HH3 & HWI3 & HIH3).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g2 LB LBL2 HIH3) as HIH32.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                (GZWD - 160) GzWriteSAU.GZZERO_TICKS_AU 0 AL RNG2 m3 st2 d2 LB LBL2 FK
                (Z_to_bv 64 GzWritePfAU.GZWU_176) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc2 lo B p g2
                ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HK MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 rc sp src; lia | lia])) Hpre3 Hrep3 HIH32)
      as (MI3 & ST3 & _ & FP3 & _ & _ & FB3 & _ & _ & _ & HB3).
    rewrite SPKV in ST3, FP3.
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP3. destruct FP3 as (RIMG2 & _).
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m3 _ p g2 Hrep3) as (_ & CSZ3 & BK3 & RG3 & _).
    assert (RSTK2 : ExecF.rng RNG2 (bv_unsigned sp - 160) 160).
    { pose proof Hpre3 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (RST & _) & _) _].
      apply (ExecF.rng_sub RNG2 _ _ (bv_unsigned sp - 160) 160 RST); rewrite ?SPKV; (first [clear - AL DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 XTOP es g g1 g2 lo rc sp src; lia | lia]). }
    
    assert (WIN2 : forall x, buf <= x < buf + len ->
              ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d2) LBL2) p g2 x).
    { intros x Hx Hfp.
      destruct CPc as ((_ & _ & _ & _ & AH3 & LR3 & _ & _ & _ & _ & KP3 & _) & _ & ND3 & _).
      destruct (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d d2 LB LBL LBL2 FK
                  m m3 p g g2 X X (bv_unsigned sp) AH0 AH3 LR0 ND0 LR3 ND3 KP3 BKc XIDS SELF2' NEW2
                  (fun x0 H => H) (fun x0 H => H) ltac:((first [clear - DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A PB1 PBz RA168 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo p rc sp src; lia | lia])) x Hfp) as [HX | HN].
      - exact (HWIN x Hx HX).
      - exact (HN (proj1 (HKEPT x Hx))). }
    rewrite (ret_pc_even _ (proj1 RA168) (proj2 RA168)).
    destruct DR2 as [(Er & _) | (Er & _)]; subst r2.
    - 
      set (PI3 := fun ms' => implMDA RNG2 (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                                             (fun hk => HM.wh_k2 buf src len (0, g2) hk) d2) st2 Q ms').
      apply (gwhA_impl_evt _ RNG2 _ st2 Q PI3); [| intros ms' H; exact H].
      eapply (GzWritePfAU.gzwu_p176AU RNG2 PI3 0 (bv_unsigned sp) m3 F2 fc2);
        [exact RIMG2 | left; reflexivity | intros HC; discriminate HC |].
      intros _.
      assert (NZ2 : gz_size g2 <> 0) by (rewrite ESZ2; exact NZ1).
      assert (SZR2 : 0 <= gz_size g2 < 2 ^ 31).
      { pose proof RG3 as RG3'. unfold gz_ranges in RG3'. destruct RG3' as (_ & _ & _ & _ & RS4 & _).
        unfold gz_u32 in RS4.
        pose proof (proj1 (proj1 HWI3)) as WOK. unfold GzWrite_m.gz_wok in WOK.
        destruct WOK as (_ & W2' & W3' & _ & _ & _ & _ & _ & _ & WS).
        destruct (Z.eq_dec (gz_size g2) 0) as [E | E]; [(first [clear - DEFL_DEPTH_A E ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A NZ2 PB1 PBz RS4 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 rc sp src; lia | lia]) |].
        assert (EW : gz_size g2 = gz_want g2) by first [ exact (proj1 (WS E)) | exact (proj1 (proj1 WS E)) ].
        lia. }
      eapply (GzWritePf2AU.gzwu_p184AU RNG2 PI3 p len (gz_size g2) (bv_unsigned sp) m3 F2 fc2 j j2
               ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact RIMG2 | exact RSTK2 | exact MI3 | exact G3 | exact G4 | exact P0 | exact BK3 | exact FB3 | exact APART
        | exact FR3 | exact CSZ3 | exact SZR2 | (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 len rc sp src; lia | lia]) | |].
      + 
        intros HGE y10''. apply ExecF.evtF_done. unfold PI3.
        apply (gwhA_k2_dir buf src len 0 g2 d2 RNG2 st2 Q _ ltac:(lia) HGE).
        assert (STK3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m3 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m3 lo (bv_unsigned sp) _ ST3 FR3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia]))); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st2 d2 m3 LBL2 fc2 B RNG2).
        { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                   rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                   aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                   GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                   (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc2 lo B m1 m3 m3 X X st2 d2 LBL2 RNG2 Hpre).
          - rewrite SPKV. lia.
          - rewrite SPKV. lia.
          - exact DKP.
          - rewrite SPKV. exact SP8.
          - rewrite SPKV. exact CHG1.
          - exact CPc.
          - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
          - exact MI3.
          - rewrite SPKV. exact (proj2 (stk_split psegsAUS m3 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia])))).
          - intros x Hx; exact Hx.
          - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
            exact (XSHD x RA HX). }
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG2 LB LBL LBL2 FK _ lo B m m3 st2 d2 fc2 buf len
                      src ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 len rc sp src; lia | lia])) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA3 : TrampSysStmt2SAU.buf_asanA m3 RNG2 buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG2 LB LBL LBL2 FK _ lo B m m3 st2 d2 fc2 buf len _ _ _ _ _ Hpre ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 len rc sp src; lia | lia])) CPOST HKEPT HHULL
                      HWIN (gwhA_fp_amem AL RNG _ m LB LBL FK d p g AH0 Hrep HIH2) HBA).
        eapply (HWD ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                  buf len src lo B m3 RNG2 st2 d2 LBL2 g2 fc2 j j2); [| exact HGE | exact origin | exact FR3].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI3 |]. split; [exact ST3 |].
        split; [exact CPOST |]. split; [exact BKc |]. split; [exact LKc |].
        split; [exact (conj HM3 (conj Hrep3 (conj HH3 (conj HWI3 HIH3)))) |].
        split; [exact NZ2 |]. split; [exact PIN3 |].
        split; [unfold GzWriteSAU.GZ_RUN_TICKS_AU; (first [clear - AN3 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 NZ2 PB1 PBz RA168 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A SZR2 TK1 TK2 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 d d1 d2 es g g1 g2 lo p rc sp src; lia | lia]) |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA3 |]. split; [exact HWIN |]. split; [exact WIN2 |].
        split; [exact POS2 | split; [exact HHULL | split; [exact HWH |]]].
        split; [rewrite DS2; exact DS1 | split; [rewrite DC2; exact DC1 | split; [exact SELF2' | split; [exact NEW2 | exact HBA]]]].
      + 
        intros HLT m4 w0 w8 y10'' y11'' MU4 WM4 MI4 BK4 FR4. apply ExecF.evtF_done. unfold PI3.
        apply (gwhA_k2_buf buf src len 0 g2 d2 RNG2 st2 Q _ ltac:(lia) HLT).
        assert (CHG34 : GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m3 m4)
          by exact (gwhA_chg (bv_unsigned sp - 160) (bv_unsigned sp - 160) (bv_unsigned sp) m3 m4 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 rc sp src; lia | lia])) MU4 WM4).
        assert (CHG34L : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m3 m4)
          by exact (gwhA_chg lo (bv_unsigned sp - 160) (bv_unsigned sp) m3 m4 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia])) MU4 WM4).
        assert (ST4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m4 lo (bv_unsigned sp - 160))
          by (eapply GzDpostSeqAU.chg_stk_belowA; [exact CHG34 | exact ST3 | (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 rc sp src; lia | lia])]).
        destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m3 m4 _ p g2 (LB ++ LBL2) lo (bv_unsigned sp)
                    Hrep3 HIH32 HB3 HP0 HPB HA CHG34L) as (Hrep4 & HWI4).
        assert (STK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m4 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m4 lo (bv_unsigned sp) _ ST4 FR4 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI3 HWI4 MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia]))); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st2 d2 m4 LBL2 fc2 B RNG2).
        { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                   rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                   aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                   GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                   (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc2 lo B m1 m3 m4 X X st2 d2 LBL2 RNG2 Hpre).
          - rewrite SPKV. lia.
          - rewrite SPKV. lia.
          - exact DKP.
          - rewrite SPKV. exact SP8.
          - rewrite SPKV. exact CHG1.
          - exact CPc.
          - rewrite SPKV. exact CHG34.
          - exact MI4.
          - rewrite SPKV. exact (proj2 (stk_split psegsAUS m4 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK4 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI3 HWI4 MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia])))).
          - intros x Hx; exact Hx.
          - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
            exact (XSHD x RA HX). }
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG2 LB LBL LBL2 FK _ lo B m m4 st2 d2 fc2 buf len
                      src ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI3 HWI4 MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 len rc sp src; lia | lia])) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA4 : TrampSysStmt2SAU.buf_asanA m4 RNG2 buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG2 LB LBL LBL2 FK _ lo B m m4 st2 d2 fc2 buf len _ _ _ _ _ Hpre ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI3 HWI4 MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 len rc sp src; lia | lia])) CPOST HKEPT HHULL
                      HWIN (gwhA_fp_amem AL RNG _ m LB LBL FK d p g AH0 Hrep HIH2) HBA).
        eapply (HWB ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                  buf len src lo B m4 RNG2 st2 d2 LBL2 g2 fc2 w0 w8); [| exact HLT | exact FR4].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI4 |]. split; [exact ST4 |].
        split; [exact CPOST |]. split; [exact BKc |]. split; [exact LKc |].
        split; [exact (conj HM3 (conj Hrep4 (conj HH3 (conj (HWI4 HWI3) HIH3)))) |].
        split; [exact NZ2 |]. split; [exact (K_LPF m3 m4 lo (bv_unsigned sp) PIN3 HA CHG34L) |].
        split; [unfold GzWriteSAU.GZ_RUN_TICKS_AU; (first [clear - AN3 DEFL_DEPTH_A DZ ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HIDP HPB HWI3 HWI4 HZD8 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A NT2 NZ2 PB1 PBz RA168 SELF1 SELF2 SELF2' SK1 SKP STRERR_DEPTH_A SZR2 TK1 TK2 TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 d d1 d2 es g g1 g2 lo p rc sp src; lia | lia]) |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA4 |]. split; [exact HWIN |]. split; [exact WIN2 |].
        split; [exact POS2 | split; [exact HHULL | split; [exact HWH |]]].
        split; [rewrite DS2; exact DS1 | split; [rewrite DC2; exact DC1 | split; [exact SELF2' | split; [exact NEW2 | exact HBA]]]].
    - 
      apply (gwhA_k2_fail buf src len g2 d2 RNG2 st2 Q _).
      eapply (GzWritePfAU.gzwu_p176AU RNG2 _ (-1) (bv_unsigned sp) m3 F2 fc2);
        [exact RIMG2 | right; reflexivity | | intros HC; discriminate HC].
      intros _.
      eapply (GzWritePfAU.gzwu_p904AU RNG2 _ (bv_unsigned sp) m3 F2 fc2); [exact RIMG2 |].
      eapply (GzWritePfAU.gzwu_epiAU RNG2 _ (bv_unsigned sp) lo m3 F2 fc2);
        [exact RIMG2 | exact RSTK2 | exact MI3 | exact ST3 | exact G1 | exact G3 | apply gwhA_frame0; exact FR3 |].
      intros ST4. apply ExecF.evtF_done.
      assert (CPF : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st2 d2 m3 LBL2 fc2 B RNG2).
      { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                 rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                 aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                 GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                 (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc2 lo B m1 m3 m3 X X st2 d2 LBL2 RNG2 Hpre).
        - rewrite SPKV. lia.
        - rewrite SPKV. lia.
        - exact DKP.
        - rewrite SPKV. exact SP8.
        - rewrite SPKV. exact CHG1.
        - exact CPc.
        - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
        - exact MI3.
        - rewrite SPKV. exact (proj2 (stk_split psegsAUS m3 lo (bv_unsigned sp - 160) (bv_unsigned sp) ST4 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A PB1 PBz SELF1 SELF2 SELF2' STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A U1 es g g1 g2 lo rc sp src; lia | lia])))).
        - intros x Hx; exact Hx.
        - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
          exact (XSHD x RA HX). }
      unfold Q, GzWriteSAU.gz_w_postAU. cbv beta iota.
      exists u0, u1, u2, (Z_to_bv 64 (-1)), ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F2, fc2, m3, LBL2.
      rewrite Z_to_bv_bv_unsigned.
      split; [reflexivity |]. split; [exact CPF |]. split; [exact BKc |]. split; [exact LKc |].
      exact (conj HM3 (conj Hrep3 (conj HH3 (conj HWI3 HIH3)))).
  Qed.

  Lemma gwhA_path_init :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      HWBT -> HWDT -> GzipInputOrigin.permitted (Layout.al_fake AL) (Layout.al_fake AL+Fake.FAKESZ) buf len ->
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 < len < 2 ^ 31 -> 0 < buf ->
      whandleA m d LBL p g ->
      gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
      Mem.bytes_at psegsAUS m buf (zbytesP src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
      gwhA_hull buf len ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x) ->
      lpinA m tp ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      gz_size g = 0 -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
      implMDA RNG (GzWriteSAU.gz_write_zAU RESV g buf src len d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL HB0 HWH HPOS HBY HLS HSRC HKEPT HHULL
           HBA HWIN HPIN Hpre Hsz HREQ.
    
    apply (gwhA_init_eq g buf src len d RNG st _ _ ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A len src; lia | lia])) Hsz).
    
    pose proof HWH as (HM & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (_ & CSZ & BK & RG & _).
    assert (P0 : 0 < p) by (eapply GzWriteIdlePfAU.gzwi_handle_posA; eassumption).
    assert (SZR : 0 <= gz_size g < 2 ^ 31) by (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HIDP HZDP Hsz MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A g src; lia | lia]).
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSAU.GZWRITE_TICKS_AU 160 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HK MEMCPY_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A src; lia | lia])) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    pose proof Hpre as [(AH0 & LR0 & ND0 & _ & _ & _ & _ & _ & PG0 & _)
                        (XTP & _ & _ & _ & _ & _ & _ & XAN0 & XTK & _ & XIDS & XTOP & _)].
    subst tp.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a2 len Ha2) as E2. subst a2.
    destruct GzWriteSAU.ticks_values_AU as (ETZ & ETW & _).
    match goal with |- implMDA _ _ _ ?QQ _ => set (Q := QQ) end.
    replace sp with (Z_to_bv 64 (bv_unsigned sp)) at 1 by apply Z_to_bv_bv_unsigned.
    set (PI := fun ms' => implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                 (fun hk => ZIface.sbind (GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g)
                              (fun rg => HM.wh_k1 buf src len rg hk)) d) st Q ms').
    apply (gwhA_impl_evt _ RNG _ st Q PI); [| intros ms' H; exact H].
    apply (GzWritePfAU.gzwu_headAU RNG PI p buf len (gz_size g) (bv_unsigned sp) lo m F fc
             ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             MI ST G1 G2 G3 G4 RIMG RSTK P0 CSZ SZR ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A len rc sp src; lia | lia])) SB BK FB APART);
      [intros L0; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A F FREE_DEPTH_A GZERROR_DEPTH_A HL L0 MEMSET_DEPTH_A PI RATPA RNG STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A a3 a4 a5 a6 a7 buf fc gp len lo m p ra rc s0 s1 s10 s11 s2 s3 s4 s5 s6 s7 s8 s9 sp src t0 t1 t2 t3 t4 t5 t6; lia | lia]) | | intros _ NS; exact (False_ind _ (NS Hsz))].
    intros _ _ m1 j j2 MU WM MI1 ST1 FR1. apply ExecF.evtF_done. unfold PI.
    
    assert (CHG1 : GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m m1)
      by exact (gwhA_chg (bv_unsigned sp - 160) (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia])) MU WM).
    assert (CHGL : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m m1)
      by exact (gwhA_chg lo (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo rc sp src; lia | lia])) MU WM).
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m1 _ p g (LB ++ LBL) lo (bv_unsigned sp)
                Hrep HIH2 HB HP0 HPB HA CHGL) as (Hrep1 & HWI1).
    assert (HWH1 : whandleA m1 d LBL p g) by exact (conj HM (conj Hrep1 (conj HH (conj (HWI1 HWI) HIH)))).
    assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
      by (apply unsigned_lit; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 G3 GZERROR_DEPTH_A HA HIDP HWI HWI1 HZDP MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo rc sp src; lia | lia])).
    assert (SP8 : (bv_unsigned sp - 160) mod 8 = 0) by (clear - G2; Z.div_mod_to_equations; (first [clear - G2 H H0 H4 q q0 r r0 sp; lia | lia])).
    assert (SPI8 : (bv_unsigned sp - 160 - GZID) mod 8 = 0) by (clear - G2 HID8; Z.div_mod_to_equations; (first [clear - DEFL_DEPTH_A FREE_DEPTH_A G2 GZERROR_DEPTH_A H H0 H4 H9 HID8 MEMSET_DEPTH_A TMALLOC_DEPTH_A q q0 q1 r r0 r1 sp; lia | lia])).
    assert (RA124 : 0 <= GzWritePfAU.GZWU_132 < 2 ^ 64 /\ GzWritePfAU.GZWU_132 mod 2 = 0)
      by (vm_compute; split; [split; [intros HC; discriminate HC | reflexivity] | reflexivity]).
    assert (RAEV : bv_unsigned (Z_to_bv 64 GzWritePfAU.GZWU_132) mod 2 = 0) by (vm_compute; reflexivity).
    assert (RA168 : bv_unsigned (Z_to_bv 64 GzWritePfAU.GZWU_176) mod 2 = 0) by (vm_compute; reflexivity).
    assert (DK : GZID <= GZWD - 160) by (unfold GzWriteSAU.GZWRITE_DEPTH_AU, GzWriteDSAU.GZWRITE_FRAME_AU; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZD8 HZDP MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo p rc sp src; lia | lia])).
    assert (DKP : 0 < GZWD - 160) by (first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo p rc sp src; lia | lia]).
    assert (PUSH := GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                      sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                      HPF L1 K_SPUSH K_EPUSH).
    assert (Hpre1 : call_preA GZID GzWriteSAU.GZINIT_TICKS_AU AL RNG m1 st d LB LBL FK
                      (Z_to_bv 64 GzWritePfAU.GZWU_132) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZWD GzWriteSAU.GZWRITE_TICKS_AU GZID GzWriteSAU.GZINIT_TICKS_AU AL RNG m m1 st d LB LBL FK
               ra (Z_to_bv 64 GzWritePfAU.GZWU_132) sp (Z_to_bv 64 RATPA) fc (bv_unsigned sp - 160) lo B Hpre).
      - exact HIDP.
      - (first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMCPY_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]).
      - (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]).
      - (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo rc sp src; lia | lia]).
      - replace (bv_unsigned sp - (bv_unsigned sp - 160)) with 160 by (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]). reflexivity.
      - rewrite ETW. unfold GzWriteSAU.GZINIT_TICKS_AU. lia.
      - exact RAEV.
      - exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (Hpre1k : call_preA (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m1 st d LB LBL FK
                       (Z_to_bv 64 GzWritePfAU.GZWU_132) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B).
    { apply (PUSH GZWD GzWriteSAU.GZWRITE_TICKS_AU (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m m1 st d LB LBL FK
               ra (Z_to_bv 64 GzWritePfAU.GZWU_132) sp (Z_to_bv 64 RATPA) fc (bv_unsigned sp - 160) lo B Hpre).
      - exact DKP.
      - (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMCPY_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]).
      - (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]).
      - (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo rc sp src; lia | lia]).
      - replace (bv_unsigned sp - (bv_unsigned sp - 160)) with 160 by (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A rc sp src; lia | lia]). reflexivity.
      - lia.
      - exact RAEV.
      - exact CHG1.
      - exact MI1.
      - exact ST1. }
    assert (PIN1 : lpinA m1 (Z_to_bv 64 RATPA)) by exact (K_LPF m m1 lo (bv_unsigned sp) HPIN HA CHGL).
    
    pose proof (HINIT (Z_to_bv 64 GzWritePfAU.GZWU_132) (Z_to_bv 64 (bv_unsigned sp - 160)) gp (Z_to_bv 64 RATPA)
                  t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 buf) (Z_to_bv 64 len) a3 a4 a5 a6 a7
                  (Z_to_bv 64 (p + 40)) s3 (Z_to_bv 64 SHB) (Z_to_bv 64 buf) s6 s7 s8 s9 s10 (Z_to_bv 64 len)
                  t3 t4 t5 t6 F fc m1 AL RNG st d LB LBL FK p g lo B Ha0 HWH1 Hsz HREQ (proj1 PIN1) Hpre1) as HG.
    unfold GzWriteSAU.gz_init_zAU in HG.
    pose proof (proj1 HWI) as WW.
    destruct (GzCompRunNoWf.init_runL6_nowf g WW Hsz (ZHooksS.gs0 d))
      as (rg & gh1 & es & ERUN & _ & _ & _ & EVOK & ETK & ENT & _ & _ & HIR).
    pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNG (Z * gzst) ZHooksD.G0
                  (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g) d rg gh1 st _ _ ERUN HG) as HG'.
    unfold GzWritePfAU.gzwu_any.
    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD RESV) ModelA.afreeD RNG (Z * gzst) (Z * gzst) ZHooksD.G0
              (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg0 hk => HM.wh_k1 buf src len rg0 hk)
              d 7 7 1 1 (gz_blks g) (GzCompRunPf.irel g) (fun rg0 => gz_blks (snd rg0)) (fun _ _ _ => True)).
    { exact (GzCompRunNoWf.init_runL6_nowf g WW Hsz). }
    { intros [r0 g0] kept ((W0' & _) & RR0 & _). cbn [fst snd] in W0', RR0.
      apply gwhA_k1_runL; [exact W0' | cbn [fst]; (first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 RR0 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g0 lo p r0 rc sp src; lia | lia]) | cbn [fst snd]; intros HR0; (first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HR0 HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 RR0 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g0 lo p r0 rc sp src; lia | lia]) | exact HL | exact HLS
                          | exact HSRC]. }
    { intros rg0. apply HM.wh_k1_lfr. }
    { exact HG'. }
    intros rg0 d1 st1 RNG1 ms1 (HQ1 & EA & DS1 & DC1 & DA1). cbn [fst snd] in EA, DS1, DC1, DA1. subst rg0.
    destruct rg as [r g1].
    unfold GzWriteSAU.gz_w_postAU in HQ1. cbv beta iota in HQ1.
    destruct HQ1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F1 & fc1
                     & m2 & LBL1 & -> & CP1 & BK1 & LK1 & HW2).
    destruct HIR as ((WW1 & PERM1 & SELF1 & _) & RR & ESK & EPOS & EHAV).
    cbn [fst snd] in WW1, PERM1, SELF1, RR, ESK, EPOS, EHAV.
    cbn [ZHooksS.gs_tick ZHooksS.gs0] in EVOK, ETK.
    rewrite ETW in XTK.
    assert (TK1 : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite DA1, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; (first [clear - DEFL_DEPTH_A DK ENT ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A XAN0 XTK d es g g1 lo rc sp src; lia | lia]). }
    
    set (X := GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g).
    assert (XBLK : forall x, X x -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
              /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros x HX. destruct (gwhA_fp_blk _ p g (LB ++ LBL) m x Hrep HIH2 HX) as (k & Hin & HR).
      exists k. split; [| exact HR]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin. }
    assert (XSHD : forall x, 0 <= x < 2 ^ 47 -> ~ X (shadow_of x)).
    { intros x Hx HX. destruct (XBLK _ HX) as (k & Hin & HR). exact (K_OSH _ _ _ _ _ k x AH0 Hin Hx HR). }
    assert (XLOC : forall x, GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) x -> ~ X x).
    { intros x Hx HX. destruct (XBLK x HX) as (k & Hin & HR).
      exact (K_OLOC _ _ _ _ _ (GzCallAU.to_ablockS k) x AH0 Hin HR Hx). }
    assert (XSTK : forall x, lo <= x -> ~ X x).
    { intros x Hx HX. destruct (XBLK x HX) as (k & Hin & HR).
      destruct (L3 _ _ _ _ _ _ AH0 Hin) as (_ & _ & HT).
      change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT. lia. }
    
    assert (CP1k : cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m1
                     st1 d1 m2 LBL1 fc1 B RNG1).
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS K_CL K_CSH K_XOS
               (GZWD - 160) GZID (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
               X lo B m1 m2 st1 d1 fc1).
      - exact HIDP.
      - exact DK.
      - rewrite SPKV. exact SPI8.
      - rewrite SPKV. unfold GzCallAU.GZA_PAGE in PG0. lia.
      - rewrite SPKV. lia.
      - reflexivity.
      - intros HLT. destruct Hpre1k as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & SW1 & _) _].
        rewrite SPKV in SZ1, SW1 |- *.
        apply (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160)
                 (bv_unsigned sp - 160 - (GZWD - 160)) (GZWD - 160 - GZID) (conj SZ1 SW1));
          clear - HLT LD G1 G5 DK HIDP; (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G5 GZERROR_DEPTH_A HIDP HLT LD MEMCPY_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A lo sp; lia | lia]).
      - exact CP1.
      - intros x Hx. rewrite SPKV in Hx. apply XSHD. clear - Hx LD G3 G5 HIDP. lia. }
    
    assert (IMG0 : AddrAUS.img_lo <= AddrAUS.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (IMG1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
      by (vm_compute; intros HC; discriminate HC).
    assert (AN1 : DState.d_alloc_n d <= DState.d_alloc_n d1) by (first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A d d1 es g g1 lo p rc sp src; lia | lia]).
    assert (AN2 : DState.d_alloc_n d1 + GzWriteSAU.GZZERO_TICKS_AU < 2 ^ 31) by (rewrite ETZ; (first [clear - DEFL_DEPTH_A DK ENT ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A XTK d d1 es g g1 lo p rc sp src; lia | lia])).
    destruct (PinnedSequenceAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 K_SN K_EN K_LPA K_LPX K_EZ IMG0 IMG1
                (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU (GZWD - 160) GzWriteSAU.GZZERO_TICKS_AU AL RNG RNG1 m1 st d
                LB LBL FK (Z_to_bv 64 GzWritePfAU.GZWU_132) (Z_to_bv 64 GzWritePfAU.GZWU_176)
                (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B X st1 d1 m2 LBL1 fc1
                Hpre1k PIN1 CP1k XLOC ltac:((first [clear - DEFL_DEPTH_A DKP ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMCPY_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 rc sp src; lia | lia])) RA168 DS1 DC1 AN1 AN2)
      as (Hpre2 & PIN2).
    
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp - 160)
                    (GzWritePfAU.gzwu_frame j (Z_to_bv 64 (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (DrvAgree.rw_cells_magree psegsAUS (fun a => bv_unsigned sp - 160 <= a < bv_unsigned sp) m1 m2 _ _);
        [| exact FR1 |].
      - intros x RA Hx.
        apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS K_CL K_CA
                 (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK
                 X lo B m1 m2 st1 d1 fc1 x CP1k).
        + rewrite SPKV. clear - Hx. lia.
        + clear - Hx G3. lia.
        + apply XSTK. clear - Hx G1. lia.
        + intros HXS. pose proof (K_XB x HXS) as HXB. clear - Hx G1 HA HXB. lia.
      - intros x Hx.
        change (Z.of_nat (cells_size (GzWritePfAU.gzwu_frame j (Z_to_bv 64 (shadow_of p + 5)) j2 ra s0 s1 s2 s3 s4 s5 s6
                  s7 s8 s9 s10 s11))) with 160 in Hx. lia. }
    
    destruct HW2 as (HM2 & Hrep2 & HH2 & HWI2 & HIH1).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g1 LB LBL1 HIH1) as HIH12.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                (GZWD - 160) GzWriteSAU.GZZERO_TICKS_AU 0 AL RNG1 m2 st1 d1 LB LBL1 FK
                (Z_to_bv 64 GzWritePfAU.GZWU_176) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc1 lo B p g1
                ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HK HWI HWI1 MEMCPY_DEPTH_A MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 rc sp src; lia | lia])) Hpre2 Hrep2 HIH12)
      as (MI2 & ST2 & _ & FP2 & _ & _ & FB2 & _ & _ & _ & HB2).
    rewrite SPKV in ST2, FP2.
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP2. destruct FP2 as (RIMG1 & _).
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m2 _ p g1 Hrep2) as (_ & CSZ2 & BK2 & RG2 & _).
    assert (RSTK1 : ExecF.rng RNG1 (bv_unsigned sp - 160) 160).
    { pose proof Hpre2 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (RST & _) & _) _].
      apply (ExecF.rng_sub RNG1 _ _ (bv_unsigned sp - 160) 160 RST); rewrite ?SPKV; (first [clear - AL DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A XTOP es g g1 lo rc sp src; lia | lia]). }
    
    assert (NEW1 : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb.
      destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (Permutation_in _ PERM1 Hb)) as [HO | HG0];
        [left; exact HO | right].
      exact (gwhA_granted_ge es (DState.d_alloc_n d) (gz_blks g) [] b EVOK XAN0 ltac:((first [clear - DEFL_DEPTH_A DK ENT ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A XTK d es g g1 lo rc sp src; lia | lia])) HG0). }
    assert (WIN1 : forall x, buf <= x < buf + len ->
              ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) p g1 x).
    { intros x Hx Hfp.
      destruct CP1 as ((_ & _ & _ & _ & AH2 & LR1 & _ & _ & _ & _ & KP1 & _) & _ & ND1 & _).
      destruct (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS K_FPK K_FRESH K_FKA L3 _ _ _ _ _ _ d d1 LB LBL LBL1 FK
                  m m2 p g g1 X X (bv_unsigned sp) AH0 AH2 LR0 ND0 LR1 ND1 KP1 BK1 XIDS SELF1 NEW1
                  (fun x0 H => H) (fun x0 H => H) ltac:((first [clear - DEFL_DEPTH_A DK ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo p rc sp src; lia | lia])) x Hfp) as [HX | HN].
      - exact (HWIN x Hx HX).
      - exact (HN (proj1 (HKEPT x Hx))). }
    rewrite (ret_pc_even _ (proj1 RA124) (proj2 RA124)).
    destruct RR as [(Er & Esz1) | (Er & Esz1)]; subst r.
    - 
      apply (gwhA_k1_fail buf src len g1 d1 RNG1 st1 Q _).
      eapply (GzWritePfAU.gzwu_p132AU RNG1 _ (-1) (bv_unsigned sp) m2 F1 fc1);
        [exact RIMG1 | right; reflexivity | | intros HC; discriminate HC].
      intros _.
      eapply (GzWritePfAU.gzwu_p904AU RNG1 _ (bv_unsigned sp) m2 F1 fc1); [exact RIMG1 |].
      eapply (GzWritePfAU.gzwu_epiAU RNG1 _ (bv_unsigned sp) lo m2 F1 fc1);
        [exact RIMG1 | exact RSTK1 | exact MI2 | exact ST2 | exact G1 | exact G3 | apply gwhA_frame0; exact FR2 |].
      intros ST3. apply ExecF.evtF_done.
      assert (CPF : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st1 d1 m2 LBL1 fc1 B RNG1).
      { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                 rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                 aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                 GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                 (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc1 lo B m1 m2 m2 X X st1 d1 LBL1 RNG1 Hpre).
        - rewrite SPKV. lia.
        - rewrite SPKV. lia.
        - exact DKP.
        - rewrite SPKV. exact SP8.
        - rewrite SPKV. exact CHG1.
        - exact CP1k.
        - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
        - exact MI2.
        - rewrite SPKV. exact (proj2 (stk_split psegsAUS m2 lo (bv_unsigned sp - 160) (bv_unsigned sp) ST3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia])))).
        - intros x Hx; exact Hx.
        - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
          exact (XSHD x RA HX). }
      unfold Q, GzWriteSAU.gz_w_postAU. cbv beta iota.
      exists t0', t1', t2', (Z_to_bv 64 (-1)), a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F1, fc1, m2, LBL1.
      rewrite Z_to_bv_bv_unsigned.
      split; [reflexivity |]. split; [exact CPF |]. split; [exact BK1 |]. split; [exact LK1 |].
      exact (conj HM2 (conj Hrep2 (conj HH2 (conj HWI2 HIH1)))).
    - 
      destruct (Z.eq_dec (gz_skip g1) 0) as [ESK0 | SK1].
      2: { set (PI1 := fun ms' => implMDA RNG1 (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                                    (fun hk => HM.wh_k1 buf src len (0, g1) hk) d1) st1 Q ms').
           apply (gwhA_impl_evt _ RNG1 _ st1 Q PI1); [| intros ms' H; exact H].
           eapply (GzWritePfAU.gzwu_p132AU RNG1 PI1 0 (bv_unsigned sp) m2 F1 fc1);
             [exact RIMG1 | left; reflexivity | intros HC; discriminate HC |].
           intros _.
           pose proof (gwhA_skip_cell m2 _ p g1 Hrep2) as CSK2.
           assert (SKR1 : 0 <= gz_skip g1 < 2 ^ 63).
           { pose proof RG2 as RGk. unfold gz_ranges, gz_s64, gz_posbound in RGk.
             destruct RGk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SKS & _ & _ & _ & _
                              & (SKL & _) & _).
             lia. }
           eapply (GzWritePfAU.gzwu_p140AU RNG1 PI1 p (gz_skip g1) (bv_unsigned sp) m2 F1 fc1);
             [exact RIMG1 | exact P0 | exact BK2 | exact FB2 | exact CSK2 | exact SKR1
             | intros S0; exact (False_ind _ (SK1 S0)) |].
           intros _ y11'. apply ExecF.evtF_done. unfold PI1.
           exact (gwhA_zero_step ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src
                    lo B m1 j j2 _ m2 RNG1 st1 d1 LBL1 g1 fc1 0 F1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    HWB HWD origin Hpre HPIN HL HB0 HLS HSRC HBY HKEPT HHULL HBA HWIN HWH Ha0 CHG1 Hpre1k PIN1 CP1k BK1 LK1
                    (conj HM2 (conj Hrep2 (conj HH2 (conj HWI2 HIH1)))) Esz1 SK1 ltac:(lia) FR2 ltac:((first [clear - AN1 DEFL_DEPTH_A DK ENT ERRNO_DEPTH_A FREE_DEPTH_A G1 G2 GZERROR_DEPTH_A HA HID8 HIDP HPB HWI HWI1 HZDP LD MEMCPY_DEPTH_A MEMSET_DEPTH_A RA124 SELF1 SK1 SKR1 STRERR_DEPTH_A TK1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A d d1 es g g1 lo p rc sp src; lia | lia])) DS1 DC1 SELF1
                    NEW1 ltac:(rewrite ESK, EPOS, EHAV; exact HPOS)). }
      apply (gwhA_skip0 buf src len 0 g1 d1 RNG1 st1 Q _ ltac:(lia) ESK0).
      set (PI2 := fun ms' => implMDA RNG1 (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                                             (fun hk => HM.wh_k2 buf src len (0, g1) hk) d1) st1 Q ms').
      apply (gwhA_impl_evt _ RNG1 _ st1 Q PI2); [| intros ms' H; exact H].
      eapply (GzWritePfAU.gzwu_p132AU RNG1 PI2 0 (bv_unsigned sp) m2 F1 fc1);
        [exact RIMG1 | left; reflexivity | intros HC; discriminate HC |].
      intros _.
      pose proof (gwhA_skip_cell m2 _ p g1 Hrep2) as CSK2. rewrite ESK0 in CSK2.
      assert (SZR1 : 0 <= gz_size g1 < 2 ^ 31).
      { unfold gz_ranges in RG2. destruct RG2 as (_ & _ & _ & _ & RS4 & _). unfold gz_u32 in RS4.
        pose proof (proj1 (proj1 HWI2)) as WOK. unfold GzWrite_m.gz_wok in WOK.
        destruct WOK as (_ & W2 & W3 & _ & _ & _ & _ & _ & _ & WS).
        destruct (Z.eq_dec (gz_size g1) 0) as [E | E]; [(first [clear - DEFL_DEPTH_A E ERRNO_DEPTH_A Esz1 FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A RS4 SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 rc sp src; lia | lia]) |].
        assert (EW : gz_size g1 = gz_want g1) by first [ exact (proj1 (WS E)) | exact (proj1 (proj1 WS E)) ].
        lia. }
      eapply (GzWritePfAU.gzwu_p140AU RNG1 PI2 p 0 (bv_unsigned sp) m2 F1 fc1);
        [exact RIMG1 | exact P0 | exact BK2 | exact FB2 | exact CSK2 | lia | | intros S0; exact (False_ind _ (S0 eq_refl))].
      intros _ y10' y11'.
      eapply (GzWritePf2AU.gzwu_p184AU RNG1 PI2 p len (gz_size g1) (bv_unsigned sp) m2 F1 fc1 j j2
               ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact RIMG1 | exact RSTK1 | exact MI2 | exact G3 | exact G4 | exact P0 | exact BK2 | exact FB2 | exact APART
        | exact FR2 | exact CSZ2 | exact SZR1 | (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 len rc sp src; lia | lia]) | |].
      + 
        intros HGE y10''. apply ExecF.evtF_done. unfold PI2.
        apply (gwhA_k2_dir buf src len 0 g1 d1 RNG1 st1 Q _ ltac:(lia) HGE).
        assert (STK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m2 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m2 lo (bv_unsigned sp) _ ST2 FR2 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia]))); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st1 d1 m2 LBL1 fc1 B RNG1).
        { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                   rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                   aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                   GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                   (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc1 lo B m1 m2 m2 X X st1 d1 LBL1 RNG1 Hpre).
          - rewrite SPKV. lia.
          - rewrite SPKV. lia.
          - exact DKP.
          - rewrite SPKV. exact SP8.
          - rewrite SPKV. exact CHG1.
          - exact CP1k.
          - rewrite SPKV. split; [intros x Hx; exact Hx | intros x _; reflexivity].
          - exact MI2.
          - rewrite SPKV. exact (proj2 (stk_split psegsAUS m2 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK2 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia])))).
          - intros x Hx; exact Hx.
          - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
            exact (XSHD x RA HX). }
        pose proof CPOST as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK _ lo B m m2 st1 d1 fc1 buf len
                      src ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 len rc sp src; lia | lia])) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA2 : TrampSysStmt2SAU.buf_asanA m2 RNG1 buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK _ lo B m m2 st1 d1 fc1 buf len _ _ _ _ _ Hpre ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 len rc sp src; lia | lia])) CPOST HKEPT HHULL
                      HWIN (gwhA_fp_amem AL RNG _ m LB LBL FK d p g AH0 Hrep HIH2) HBA).
        eapply (HWD ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                  buf len src lo B m2 RNG1 st1 d1 LBL1 g1 fc1 j j2); [| exact HGE | exact origin | exact FR2].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI2 |]. split; [exact ST2 |].
        split; [exact CPOST |]. split; [exact BK1 |]. split; [exact LK1 |].
        split; [exact (conj HM2 (conj Hrep2 (conj HH2 (conj HWI2 HIH1)))) |].
        split; [exact Esz1 |]. split; [exact PIN2 |].
        split; [rewrite TK1; unfold GzWriteSAU.GZ_RUN_TICKS_AU; (first [clear - DEFL_DEPTH_A ENT ERRNO_DEPTH_A Esz1 FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A SZR1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A d es g g1 rc sp src; lia | lia]) |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA2 |]. split; [exact HWIN |]. split; [exact WIN1 |].
        split; [rewrite ESK, EPOS, EHAV; exact HPOS | split; [exact HHULL | split; [exact HWH |]]].
        split; [exact DS1 | split; [exact DC1 | split; [exact SELF1 | split; [exact NEW1 | exact HBA]]]].
      + 
        intros HLT m3 w0 w8 y10'' y11'' MU3 WM3 MI3 BK3 FR3. apply ExecF.evtF_done. unfold PI2.
        apply (gwhA_k2_buf buf src len 0 g1 d1 RNG1 st1 Q _ ltac:(lia) HLT).
        assert (CHG23 : GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m2 m3)
          by exact (gwhA_chg (bv_unsigned sp - 160) (bv_unsigned sp - 160) (bv_unsigned sp) m2 m3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 rc sp src; lia | lia])) MU3 WM3).
        assert (CHG23L : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m2 m3)
          by exact (gwhA_chg lo (bv_unsigned sp - 160) (bv_unsigned sp) m2 m3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia])) MU3 WM3).
        assert (ST3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m3 lo (bv_unsigned sp - 160))
          by (eapply GzDpostSeqAU.chg_stk_belowA; [exact CHG23 | exact ST2 | (first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 rc sp src; lia | lia])]).
        destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m2 m3 _ p g1 (LB ++ LBL1) lo (bv_unsigned sp)
                    Hrep2 HIH12 HB2 HP0 HPB HA CHG23L) as (Hrep3 & HWI3).
        assert (STK3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m3 lo (bv_unsigned sp))
          by (apply (gwhA_stk_up m3 lo (bv_unsigned sp) _ ST3 FR3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 HWI2 HWI3 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia]))); reflexivity).
        assert (CPOST : cpostA GZWD sp (Z_to_bv 64 RATPA) AL RNG LB LBL FK X lo m st1 d1 m3 LBL1 fc1 B RNG1).
        { apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                   rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                   aresv_okS aclientS K_AHF L3 L5 K_RXF K_SCF K_RTF K_GLF L1 K_SWR K_EWR K_TR K_MO K_CL K_CSH K_XOS
                   GZWD (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp
                   (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc fc1 lo B m1 m2 m3 X X st1 d1 LBL1 RNG1 Hpre).
          - rewrite SPKV. lia.
          - rewrite SPKV. lia.
          - exact DKP.
          - rewrite SPKV. exact SP8.
          - rewrite SPKV. exact CHG1.
          - exact CP1k.
          - rewrite SPKV. exact CHG23.
          - exact MI3.
          - rewrite SPKV. exact (proj2 (stk_split psegsAUS m3 lo (bv_unsigned sp - 160) (bv_unsigned sp) STK3 ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A G1 GZERROR_DEPTH_A HWI HWI1 HWI2 HWI3 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 lo rc sp src; lia | lia])))).
          - intros x Hx; exact Hx.
          - intros x Hx HX. rewrite SPKV in Hx. assert (RA : 0 <= x < 2 ^ 47) by (clear - Hx G1 G3 G5; (first [clear - G1 G3 G5 Hx lo sp x; lia | lia])).
            exact (XSHD x RA HX). }
        pose proof CPOST as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
        pose proof (gwhA_inv_bytes GZWD sp (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK _ lo B m m3 st1 d1 fc1 buf len
                      src ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI HWI1 HWI2 HWI3 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 len rc sp src; lia | lia])) HBY CPOST HKEPT HWIN) as BYS.
        assert (BA3 : TrampSysStmt2SAU.buf_asanA m3 RNG1 buf len)
          by exact (gwhA_bak sp (Z_to_bv 64 RATPA) AL RNG RNG1 LB LBL LBL1 FK _ lo B m m3 st1 d1 fc1 buf len _ _ _ _ _ Hpre ltac:((first [clear - DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A HL HWI HWI1 HWI2 HWI3 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A es g g1 len rc sp src; lia | lia])) CPOST HKEPT HHULL
                      HWIN (gwhA_fp_amem AL RNG _ m LB LBL FK d p g AH0 Hrep HIH2) HBA).
        eapply (HWB ra sp gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g
                  buf len src lo B m3 RNG1 st1 d1 LBL1 g1 fc1 w0 w8); [| exact HLT | exact FR3].
        unfold WriterContinuationAU.wr_invA.
        split; [exact Hpre |]. split; [exact HPIN |]. split; [exact MI3 |]. split; [exact ST3 |].
        split; [exact CPOST |]. split; [exact BK1 |]. split; [exact LK1 |].
        split; [exact (conj HM2 (conj Hrep3 (conj HH2 (conj (HWI3 HWI2) HIH1)))) |].
        split; [exact Esz1 |]. split; [exact (K_LPF m2 m3 lo (bv_unsigned sp) PIN2 HA CHG23L) |].
        split; [rewrite TK1; unfold GzWriteSAU.GZ_RUN_TICKS_AU; (first [clear - DEFL_DEPTH_A ENT ERRNO_DEPTH_A Esz1 FREE_DEPTH_A GZERROR_DEPTH_A HWI HWI1 HWI2 HWI3 MEMSET_DEPTH_A SELF1 STRERR_DEPTH_A SZR1 TMALLOC_DEPTH_A TSWRITE_DEPTH_A d es g g1 rc sp src; lia | lia]) |].
        split; [exact HL |]. split; [exact HB0 |]. split; [exact HLS |]. split; [exact HSRC |].
        split; [exact (proj1 BYS) |]. split; [exact (proj2 BYS) |].
        split; [exact HKEPT |]. split; [exact BA3 |]. split; [exact HWIN |]. split; [exact WIN1 |].
        split; [rewrite ESK, EPOS, EHAV; exact HPOS | split; [exact HHULL | split; [exact HWH |]]].
        split; [exact DS1 | split; [exact DC1 | split; [exact SELF1 | split; [exact NEW1 | exact HBA]]]].
  Qed.

  Lemma gwhA_path_zero :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      HWBT -> HWDT -> GzipInputOrigin.permitted (Layout.al_fake AL) (Layout.al_fake AL+Fake.FAKESZ) buf len ->
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 < len < 2 ^ 31 -> 0 < buf ->
      whandleA m d LBL p g ->
      gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
      Mem.bytes_at psegsAUS m buf (zbytesP src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
      gwhA_hull buf len ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len ->
      (forall x, buf <= x < buf + len -> ~ GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g x) ->
      lpinA m tp ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      gz_size g <> 0 -> gz_skip g <> 0 ->
      implMDA RNG (GzWriteSAU.gz_write_zAU RESV g buf src len d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL HB0 HWH HPOS HBY HLS HSRC HKEPT HHULL
           HBA HWIN HPIN Hpre Hsz Hsk.
    
    apply (gwhA_noinit g buf src len d RNG st _ _ ltac:(lia) Hsz).
    
    pose proof HWH as (HM & Hrep & HH & HWI & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (_ & CSZ & BK & RG & _).
    assert (P0 : 0 < p) by (eapply GzWriteIdlePfAU.gzwi_handle_posA; eassumption).
    assert (SKR : 0 <= gz_skip g < 2 ^ 63).
    { pose proof RG as RGk. unfold gz_ranges, gz_s64, gz_posbound in RGk.
      destruct RGk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SKS & _ & _ & _ & _
                       & (SKL & _) & _).
      lia. }
    assert (SZR : 0 <= gz_size g < 2 ^ 31).
    { unfold gz_ranges in RG. destruct RG as (_ & _ & _ & _ & RS4 & _). unfold gz_u32 in RS4.
      pose proof (proj1 (proj1 HWI)) as WOK. unfold GzWrite_m.gz_wok in WOK.
      destruct WOK as (_ & W2 & W3 & _ & _ & _ & _ & _ & _ & WS).
      destruct (Z.eq_dec (gz_size g) 0) as [E | E]; [lia |].
      assert (EW : gz_size g = gz_want g) by first [ exact (proj1 (WS E)) | exact (proj1 (proj1 WS E)) ].
      lia. }
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSAU.GZWRITE_TICKS_AU 160 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    pose proof Hpre as [_ (XTP & _)]. subst tp.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a2 len Ha2) as E2. subst a2.
    match goal with |- implMDA _ _ _ ?QQ _ => set (Q := QQ) end.
    replace sp with (Z_to_bv 64 (bv_unsigned sp)) at 1 by apply Z_to_bv_bv_unsigned.
    set (PI := fun ms' => implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                                         (fun hk => HM.wh_k1 buf src len (0, g) hk) d) st Q ms').
    apply (gwhA_impl_evt _ RNG _ st Q PI); [| intros ms' H; exact H].
    apply (GzWritePfAU.gzwu_headAU RNG PI p buf len (gz_size g) (bv_unsigned sp) lo m F fc
             ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             MI ST G1 G2 G3 G4 RIMG RSTK P0 CSZ SZR ltac:(lia) SB BK FB APART).
    - intros L0. lia.
    - intros _ S0. exact (False_ind _ (Hsz S0)).
    - intros _ _ m1 j j2 y10 MU WM MI1 ST1 FR1.
      assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m m1)
        by exact (gwhA_chg lo (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ltac:(lia) MU WM).
      assert (CHG1 : GzCallAU.gz_stk_chgA psegsAUS (bv_unsigned sp - 160) (bv_unsigned sp) m m1)
        by exact (gwhA_chg (bv_unsigned sp - 160) (bv_unsigned sp - 160) (bv_unsigned sp) m m1 ltac:(lia) MU WM).
      destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m1 _ p g (LB ++ LBL) lo (bv_unsigned sp)
                  Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep1 & HWI1).
      pose proof (gwhA_skip_cell m1 _ p g Hrep1) as CSK1.
      destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m1 _ p g Hrep1) as (_ & CSZ1 & BK1 & _ & _).
      apply (GzWritePfAU.gzwu_p140AU RNG PI p (gz_skip g) (bv_unsigned sp) m1 F fc ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 y10
               (Z_to_bv 64 buf) (Z_to_bv 64 len) a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 40)) s3 (Z_to_bv 64 buf) s6 s7 s8 s9 s10
               (Z_to_bv 64 len) t3 t4 t5 t6 RIMG P0 BK1 FB CSK1 SKR).
      { intros S0. exact (False_ind _ (Hsk S0)). }
      intros _ y11'. apply ExecF.evtF_done. unfold PI.
      
      assert (SPKV : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160)) = bv_unsigned sp - 160)
        by (apply unsigned_lit; lia).
      assert (RAEV : bv_unsigned (Z_to_bv 64 GzWritePfAU.GZWU_176) mod 2 = 0) by (vm_compute; reflexivity).
      assert (DZ : GZZD <= GZWD - 160) by (unfold GzWriteSAU.GZWRITE_DEPTH_AU, GzWriteDSAU.GZWRITE_FRAME_AU; lia).
      assert (DKP : 0 < GZWD - 160) by lia.
      assert (PUSH := GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                        sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                        HPF L1 K_SPUSH K_EPUSH).
      assert (Hpre1k : call_preA (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m1 st d LB LBL FK
                         (Z_to_bv 64 GzWritePfAU.GZWU_176) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) fc lo B).
      { apply (PUSH GZWD GzWriteSAU.GZWRITE_TICKS_AU (GZWD - 160) GzWriteSAU.GZWRITE_TICKS_AU AL RNG m m1 st d LB LBL FK
                 ra (Z_to_bv 64 GzWritePfAU.GZWU_176) sp (Z_to_bv 64 RATPA) fc (bv_unsigned sp - 160) lo B Hpre).
        - exact DKP.
        - lia.
        - lia.
        - lia.
        - replace (bv_unsigned sp - (bv_unsigned sp - 160)) with 160 by lia. reflexivity.
        - lia.
        - exact RAEV.
        - exact CHG1.
        - exact MI1.
        - exact ST1. }
      assert (PIN1 : lpinA m1 (Z_to_bv 64 RATPA)) by exact (K_LPF m m1 lo (bv_unsigned sp) HPIN HA CHG).
      assert (CHGR : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160))) m1 m1)
        by exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAUS m1) (fun x _ => eq_refl)).
      assert (ST1k : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m1 lo
                       (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 160))))
        by (rewrite SPKV; exact ST1).
      assert (CPr : cpostA (GZWD - 160) (Z_to_bv 64 (bv_unsigned sp - 160)) (Z_to_bv 64 RATPA) AL RNG LB LBL FK
                      (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) lo m1 st d m1 LBL fc B RNG)
        by (eapply GzDpostSeqAU.gz_call_post_frameA; eassumption).
      assert (BKr : GzCallAU.gz_bkeepA d d LBL (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g))
        by (intros x e Hx; left; exact Hx).
      assert (LKr : GzCallAU.gz_lkeepA d d LBL LBL)
        by (intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)).
      exact (gwhA_zero_step ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g buf len src
               lo B m1 j j2 (Z_to_bv 64 GzWritePfAU.GZWU_176) m1 RNG st d LBL g fc 0 F _ _ _ _ _ _ _ _ _ _ _ _ _ _
               HWB HWD origin Hpre HPIN HL HB0 HLS HSRC HBY HKEPT HHULL HBA HWIN HWH Ha0 CHG1 Hpre1k PIN1 CPr BKr LKr
               (conj HM (conj Hrep1 (conj HH (conj (HWI1 HWI) HIH)))) Hsz Hsk ltac:(lia) FR1 ltac:(lia) eq_refl eq_refl
               eq_refl (fun b Hb => or_introl Hb) HPOS).
  Qed.

  Theorem gz_write_headAU : gwhA_stmt.
  Proof.
    unfold gwhA_stmt, WriterContinuationAU.wr_head_stmtA, NativeWriteSpecAU.gz_write_stmtAU.
    intros HWB HWD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf len src lo B origin Ha0 Ha1 Ha2 HL HB0 HWH HPOS HBY HLS HSRC HKEPT HHULL HBA HWIN
           HREQ HPIN Hpre.
    destruct (Z.eq_dec len 0) as [E0 | NZ].
    - rewrite E0 in Ha2 |- *.
      exact (gwhA_len0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m AL RNG st d LB LBL FK p g buf src lo B Ha0 Ha1 Ha2 HWH Hpre).
    - assert (HL1 : 0 < len < 2 ^ 31) by lia.
      assert (HB1 : 0 < buf) by (apply HB0; lia).
      destruct (Z.eq_dec (gz_size g) 0) as [S0 | S1].
      + exact (gwhA_path_init ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                 t6 F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL1 HB1 HWH HPOS HBY HLS HSRC
                 HKEPT HHULL HBA HWIN HPIN Hpre S0 (HREQ S0)).
      + destruct (Z.eq_dec (gz_skip g) 0) as [K0 | K1].
        * exact (gwhA_path_nocall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                   t4 t5 t6 F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL1 HB1 HWH HPOS HBY HLS
                   HSRC HKEPT HHULL HBA HWIN HPIN Hpre S1 K0).
        * exact (gwhA_path_zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                   t4 t5 t6 F fc m AL RNG st d LB LBL FK p g buf len src lo B HWB HWD origin Ha0 Ha1 Ha2 HL1 HB1 HWH HPOS HBY HLS
                   HSRC HKEPT HHULL HBA HWIN HPIN Hpre S1 K1).
  Qed.
End WriterHeadAU.
