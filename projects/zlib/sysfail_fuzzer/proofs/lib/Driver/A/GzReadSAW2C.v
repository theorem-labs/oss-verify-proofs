(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzReadSAW2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzReadSAW2C.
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
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables GZAVAIL_DEPTH_SA GZLOOK_DEPTH_SA GZDECOMP_DEPTH_SA GZFETCH_DEPTH_SA : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rdcBKDHA :=
    (GzReadSAW2.rd_contractBKDHA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation rdocBKDHA :=
    (GzReadSAW2.rdo_contractBKDHA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation rd_hpostW2A := (GzReadSAW2.rd_hpostW2A gz_defrep gz_infrep).
  #[local] Abbreviation blk_mkeepA := GzReadSAW2.blk_mkeepA.

  Definition gz_avail_stmtSAW2K : Prop :=
    forall p g a1 a2,
      rdocBKDHA GZAVAIL_DEPTH_SA GzReadP.GZAVAIL_TICKS_S AddrAS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g)
        fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
        (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_how g <> COPY)
        (fun _ => True)
        (fun m _ tp => GzCallA.gz_locale_pinA psegsAS LOCPS m tp) GzReadP.no_buf
        snd (fun _ _ => True)
        (fun r m L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
            
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                 m' (Mem.wa a) = m (Mem.wa a))).

  Definition gz_look_stmtSAW2K : Prop :=
    forall p g a1 a2,
      rdcBKDHA GZLOOK_DEPTH_SA GzReadP.GZLOOK_TICKS_S AddrAS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ gz_how g = LOOK
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadSAW2.rd_f2sA g)
        (fun m _ tp => GzCallA.gz_locale_pinA psegsAS LOCPS m tp) GzReadP.no_buf
        snd (fun r d' => GzReadSAW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_decomp_out_stmtSAW2K : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHA GZDECOMP_DEPTH_SA GzReadPW2.GZDECOMP_TICKS_W AddrAS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadSAW2.rd_f2sA g)
        (fun m L tp => (exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsAS m (p + 160) [C8 (wz (LibBlkMapA.ab3_addr k))] /\ rw_cells psegsAS m (p + 168) [C4 (wz (2 * gz_size g))])
           /\ GzCallA.gz_locale_pinA psegsAS LOCPS m tp)
        GzReadP.no_buf
        snd (fun r d' => GzReadSAW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_fetch_stmtSAW2K : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHA GZFETCH_DEPTH_SA GzReadPW2.GZFETCH_TICKS_W AddrAS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadSAW2.rd_f2sA g)
        (fun m _ tp => GzCallA.gz_locale_pinA psegsAS LOCPS m tp) GzReadP.no_buf
        snd (fun r d' => GzReadSAW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).
End GzReadSAW2C.
