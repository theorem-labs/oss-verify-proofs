(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzReadSkipNx LibBlkMapA GzStateBlkA GzReadRunL GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcSkipS GzUngetcSkipS2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition sk_oldkeepA (d d' : DSA) : Prop :=
  forall (x : N) (e : aptrA * Z), Z.of_N x < DState.d_alloc_n d ->
    ZHooksD.blk_lookup x (DState.d_blocks d') = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e.
 
Definition sk_ownkeepA (own : list N) (d d' : DSA) : Prop :=
  forall (x : N) (e : aptrA * Z), ~ In x own ->
    ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d') = Some e.

 
Definition skX0A (d0 : DSA) (LBL : list ablk3) (p : Z) (g0 : gzst) : Z -> Prop :=
  fun a => GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d0) LBL) p g0 a \/ (fun _ : Z => False) a.

 
#[local] Abbreviation eof_after := GzUngetcSkipS2.eof_after.
#[local] Abbreviation skip_after := GzUngetcSkipS.skip_after.

Section SkipInvA.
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
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU : Z.
  Variable LOCPS : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Abbreviation DSK := (Z.max GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU).
  #[local] Abbreviation TSK := (6 + GzReadPW2.GZFETCH_TICKS_W).
  #[local] Abbreviation zlA m d := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m d).

   
  Definition sk_entryA (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word)
      (fc0 : bv 32) : Prop :=
    skip_piecesA S
    /\ bv_unsigned (wz (ss_retf S)) mod 2 = 0 /\ bv_unsigned (wz (ss_rete S)) mod 2 = 0
    /\ ss_fr S p fr
    /\ call_preA DSK TSK L RNG m0 st0 d0 LB LBL FK raC (wz (SP - ss_fs S)) tp fc0 lo B
    /\ lpinA m0 tp
    /\ (p + 248 <= SP - ss_fs S \/ SP <= p)
    /\ repA m0 (bmapA (DState.d_blocks d0) LBL) p g0
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d0) LBL) g0 (LB ++ LBL)
    /\ In (ss_str S, GzReadM.msg_unexpected_eof) RoLitSAU.gz_ro_lits
    /\ Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size fr) <= ss_fs S.

   
  Definition sk_coreA (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst)
      (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst) : Prop :=
     
    call_postA DSK (wz (SP - ss_fs S)) tp L RNG LB LBL FK (skX0A d0 LBL p g0) lo m0 st d m LBL1 fc B RNG1
    /\ GzCallAU.gz_bkeepA d0 d LBL (skX0A d0 LBL p g0)
    /\ GzCallAU.gz_lkeepA d0 d LBL LBL1
    /\ sk_oldkeepA d0 d /\ sk_ownkeepA (gz_blks g0) d0 d
    /\ GzReadSAUW2.blk_mkeepA g0 g (bmapA (DState.d_blocks d0) LBL) (bmapA (DState.d_blocks d) LBL1)
    /\ gz_self g = gz_self g0
    /\ (forall b, In b (gz_blks g) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b)
    /\ DState.d_sched32 d = DState.d_sched32 d0 /\ DState.d_cfg d = DState.d_cfg d0
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d
     
    /\ repA m (bmapA (DState.d_blocks d) LBL1) p g
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL1) g (LB ++ LBL1)
    /\ GzUngetcInvP.INV g /\ GzBoundS.gz_lowU g
    /\ gz_pos g + gz_skip g = gz_pos g0 + gz_skip g0 /\ gz_pos g + gz_skip g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
    /\ GzReadSAUW2.rd_f2sA g d
     
    /\ sk_midA (ss_fs S) m RNG1 SP lo fr /\ gz_blkA m p /\ gz_fpA RNG1 p
    /\ lpinA m tp.

   
  Definition sk_curA (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (f n : nat)
      (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst) : Prop :=
    sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st d m LBL1 fc RNG1 g
    /\ DState.d_alloc_n d + GzReadRunL.gz_psiL g <= DState.d_alloc_n d0 + 6
    /\ 0 < gz_skip g
    /\ (exists L0, GzReadSkipNx.skip_nx f n g (GzRunFacts.gs_app (ZHooksS.gs0 d) L0)).

   
  Definition sk_fetch_postA (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (f n' : nat)
      (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint) (rcF : Z) (g1 : gzst)
      : Prop :=
    sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st2 d2 m2 LBL2 fc2 RNG2 g1
    /\ (rcF = 0 \/ rcF = -1) /\ 0 < gz_skip g1
    /\ DState.d_alloc_n d2 <= DState.d_alloc_n d0 + 6
    /\ (~ (rcF = -1 /\ gz_have g1 = 0) ->
          DState.d_alloc_n d2 + GzReadRunL.gz_psiL g1 <= DState.d_alloc_n d0 + 6
          /\ (gz_skip g1 <> 0 -> exists L0, GzReadSkipNx.skip_nx f n' g1 (GzRunFacts.gs_app (ZHooksS.gs0 d2) L0))).

  

  Definition sk_fold_stmtA (S : skip_siteA) : Prop :=
    forall (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z)
           (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word) (fc0 : bv 32)
           (st1 : PStateA) (d1 : DSA) (m1 : mem) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint) (g1 : gzst)
           (Dk : Z) (Xk : Z -> Prop)
           (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3) (fc2 : bv 32) (RNG2 : footprint) (g2 : gzst),
      sk_entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
      sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st1 d1 m1 LBL1 fc1 RNG1 g1 ->
      0 < Dk -> Dk <= DSK -> Dk mod 8 = 0 ->
      (forall a, Xk a -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL1) p g1 a) ->
      call_postA Dk (wz (SP - ss_fs S)) tp L RNG1 LB LBL1 FK Xk lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
      GzCallAU.gz_bkeepA d1 d2 LBL1 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL1) p g1) ->
      GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 ->
      sk_oldkeepA d1 d2 -> sk_ownkeepA (gz_blks g1) d1 d2 ->
      GzReadSAUW2.blk_mkeepA g1 g2 (bmapA (DState.d_blocks d1) LBL1) (bmapA (DState.d_blocks d2) LBL2) ->
      gz_self g2 = gz_self g1 ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
      DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
      DState.d_alloc_n d1 <= DState.d_alloc_n d2 -> DState.d_alloc_n d2 < 2 ^ 31 ->
       
      repA m2 (bmapA (DState.d_blocks d2) LBL2) p g2 ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
      GzUngetcInvP.INV g2 -> GzBoundS.gz_lowU g2 ->
      gz_pos g2 + gz_skip g2 = gz_pos g0 + gz_skip g0 -> gz_pos g2 + gz_skip g2 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
      GzReadSAUW2.rd_f2sA g2 d2 ->
      sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st2 d2 m2 LBL2 fc2 RNG2 g2.

  

  Definition sk_pre_stmtA (S : skip_siteA) : Prop :=
    forall (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B p : Z)
           (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word) (fc0 : bv 32)
           (st1 : PStateA) (d1 : DSA) (m1 : mem) (LBL1 : list ablk3) (fc1 : bv 32) (RNG1 : footprint) (g1 : gzst)
           (D2 T2 : Z) (ra2 : word),
      sk_entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
      sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st1 d1 m1 LBL1 fc1 RNG1 g1 ->
      0 < D2 <= DSK -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d1 + T2 < 2 ^ 31 ->
      call_preA D2 T2 L RNG1 m1 st1 d1 LB LBL1 FK ra2 (wz (SP - ss_fs S)) tp fc1 lo B.

  

  Definition sk_fetch_turn_stmtA (S : skip_siteA) : Prop :=
    forall (f n' : nat) (SP lo B p : Z) (tp gp x1 x2 raC : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
           (FK : list ablock) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (fc0 : bv 32)
           (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst)
           (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
           (K : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop),
      (GzReadM.GZ_RD_FUEL <= f)%nat ->
      sk_entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
      sk_curA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 f (Datatypes.S n') st d m LBL1 fc RNG1 g ->
      gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
      (forall (rcF : Z) (g1 : gzst) (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3) (fc2 : bv 32)
              (RNG2 : footprint) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
         sk_fetch_postA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 f n' st2 d2 m2 LBL2 fc2 RNG2 rcF g1 ->
         ImplA.implMDA RNG2 (zlA (fun hk => skip_after f n' hk (rcF, g1)) d2) st2 K
           (sk_msA (ss_fs S) (ss_loop S p x1 x2) (ss_retf S) (wz (ss_retf S)) gp tp t0' t1' t2' (wz rcF) a1' a2' a3'
              a4' a5' a6' a7' t3' t4' t5' t6' F' fc2 m2 SP)) ->
      ImplA.implMDA RNG1
        (zlA (fun hk => ZIface.sbind
                          (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                             hk f g)
                          (fun r => skip_after f n' hk r)) d) st K
        (sk_msA (ss_fs S) (ss_loop S p x1 x2) AddrAUS.f_gz_fetch (wz (ss_retf S)) gp tp t0 t1 t2 (wz p) a1 a2 a3 a4
           a5 a6 a7 t3 t4 t5 t6 F fc m SP).

  

  Definition sk_eofmsg_turn_stmtA (S : skip_siteA) : Prop :=
    forall (f n' : nat) (SP lo B p : Z) (tp gp x1 x2 raC : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
           (FK : list ablock) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (fc0 : bv 32)
           (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst)
           (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
           (K : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop),
      (GzReadM.GZ_RD_FUEL <= f)%nat ->
      sk_entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
      sk_curA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 f (Datatypes.S n') st d m LBL1 fc RNG1 g ->
      gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 -> gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
      (forall (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint) (g'' : gzst)
              (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
         sk_coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st' d' m' LBL' fc' RNG' g'' ->
         DState.d_alloc_n d' <= DState.d_alloc_n d0 + 6 ->
         gz_have g'' = 0 -> gz_eof g'' <> 0 -> gz_avail_in g'' = 0 ->
         ImplA.implMDA RNG' (zlA (fun _ => eof_after g'') d') st' K
           (sk_msA (ss_fs S) (ss_tail S p x1 x2) (ss_rete S) (wz (ss_rete S)) gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5'
              a6' a7' t3' t4' t5' t6' F' fc' m' SP)) ->
      ImplA.implMDA RNG1
        (zlA (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                          (fun g1 => eof_after g1)) d) st K
        (sk_msA (ss_fs S) (ss_tail S p x1 x2) AddrAUS.f_gz_error (wz (ss_rete S)) gp tp t0 t1 t2 (wz p) (wz (-5))
           (wz (ss_str S)) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
End SkipInvA.
