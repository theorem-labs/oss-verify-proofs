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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU GzReadSAUW2.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzReadSAUW2C.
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
   
  Variables GZAVAIL_DEPTH_SAU GZLOOK_DEPTH_SAU GZDECOMP_DEPTH_SAU GZFETCH_DEPTH_SAU GZSKIP_DEPTH_SAU GZLOAD_DEPTH_SAU : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rdcBKDHA :=
    (GzReadSAUW2.rd_contractBKDHA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation rdocBKDHA :=
    (GzReadSAUW2.rdo_contractBKDHA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV gz_defrep gz_infrep).
  #[local] Abbreviation rd_hpostW2A := (GzReadSAUW2.rd_hpostW2A gz_defrep gz_infrep).
  #[local] Abbreviation blk_mkeepA := GzReadSAUW2.blk_mkeepA.
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).

   
  Definition GZSKIP_TICKS_WAU : Z := 15.
  Lemma GZSKIP_TICKS_WAU_ok : 6 + GzReadPW2.GZFETCH_TICKS_W <= GZSKIP_TICKS_WAU.
  Proof. unfold GZSKIP_TICKS_WAU, GzReadPW2.GZFETCH_TICKS_W. lia. Qed.

  Definition gz_avail_stmtSAUW2K : Prop :=
    forall p g a1 a2,
      rdocBKDHA GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g)
        fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ gz_how g <> COPY)
        (fun _ => True)
        (fun m _ tp => errno_addrA tp mod 4 = 0 /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        snd (fun _ _ => True)
        (fun r m L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                 m' (Mem.wa a) = m (Mem.wa a))).

  Definition gz_look_stmtSAUW2K : Prop :=
    forall p g a1 a2,
      rdcBKDHA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ gz_how g = LOOK
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadSAUW2.rd_f2sA g)
        (fun m _ tp => errno_addrA tp mod 4 = 0 /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        snd (fun r d' => GzReadSAUW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_decomp_out_stmtSAUW2K : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHA GZDECOMP_DEPTH_SAU GzReadSAUW2.GZDECOMP_TICKS_WAU AddrAUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadSAUW2.rd_f2sA g)
        (fun m L tp => errno_addrA tp mod 4 = 0 /\ (exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsAUS m (p + 160) [C8 (GzReadP.wz (LibBlkMapA.ab3_addr k))]
           /\ rw_cells psegsAUS m (p + 168) [C4 (GzReadP.wz (2 * gz_size g))])
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        GzReadP.no_buf
        snd (fun r d' => GzReadSAUW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_fetch_stmtSAUW2K : Prop :=
    forall p g a1 a2 (f : nat), (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHA GZFETCH_DEPTH_SAU GzReadPW2.GZFETCH_TICKS_W AddrAUS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadSAUW2.rd_f2sA g)
        (fun m _ tp => errno_addrA tp mod 4 = 0 /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        snd (fun r d' => GzReadSAUW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_skip_stmtSAUW2K : Prop :=
    forall p g a1 a2 (f sf : nat), (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDHA GZSKIP_DEPTH_SAU GZSKIP_TICKS_WAU AddrAUS.f_gz_skip
        (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
        fst p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ 0 < gz_skip g /\ (gz_how g = COPY -> gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (GzReadSAUW2.rd_f2sA g)
        (fun m _ tp => errno_addrA tp mod 4 = 0 /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp) GzReadP.no_buf
        snd (fun r d' => GzReadSAUW2.rd_f2sA (snd r) d')
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ blk_mkeepA g (snd r) L L'
           /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

  Definition gz_load_in_B2K_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdocBKDHA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ 0 < gz_size g /\ GzPathS.gz_path_ok g)
        (fun _ => True)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = LibBlkMapA.ab3_addr k + gz_avail_in g
                          /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ (forall a, hv <= a < hv + 4 -> ~ gzfpA L p g a /\ ~ xsysA tp a
                /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall a, hv <= a < hv + 4 -> ~ GzCallAU.gz_locale_fpA LOCPS tp a)
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        (fun a => hv <= a < hv + 4)
        (fun r => gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) (snd (fst r)))) (snd r))
        (fun _ _ => True)
        (fun r m L m' L' => let '(_, bytes, g1) := r in
           repA m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]
           /\ blk_mkeepA g (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1) L L'
           /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
           /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
                 forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                 m' (Mem.wa a) = m (Mem.wa a))).
End GzReadSAUW2C.
