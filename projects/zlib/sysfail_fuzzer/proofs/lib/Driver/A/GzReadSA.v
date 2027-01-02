(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section GzReadSA.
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
   
  Variable RESV : list (Z * Z).
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables GZAVAIL_DEPTH_SA GZLOOK_DEPTH_SA GZDECOMP_DEPTH_SA GZFETCH_DEPTH_SA GZREAD_DEPTH_SA GZREADX_DEPTH_SA : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation xsysA := (GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.

   
  Definition repA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzStateA.gzrepA gz_defrep gz_infrep m L p g.

  

  Definition rdo_contractA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> a < bv_unsigned sp - D \/ bv_unsigned sp <= a) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st
        (fun r st' RNG' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAS)).

   
  Definition rd_contractA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ _ m' L' => Q res m' L').

  

  Definition rdo_contractBA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> aclientS (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp) a) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st
        (fun r st' RNG' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAS)).
  Definition rd_contractBA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ _ m' L' => Q res m' L').

   
  Definition rd_hpostA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> Prop :=
    fun res m' L' => repA m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res).
  

  Definition buf_preA (p : Z) (g : gzst) (b n : Z) : mem -> (N -> option ablk3) -> word -> Prop :=
    fun m L tp => (exists junk, rw_cells psegsAS m b [CB (Z.to_nat n) junk])
      /\ (0 < n -> GzStateA.blk_shA m b n)
      /\ forall a, GzReadP.in_buf b n a -> ~ gzfpA L p g a /\ ~ xsysA tp a.
  Definition buf_bytesA (b : Z) (bytes : list Z) (m' : mem) : Prop :=
    rw_cells psegsAS m' b [CB (length bytes) (map (Z_to_bv 8) bytes)].
   
  Definition rep_hnA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (h nx : Z) : Prop :=
    exists m0, repA m0 L p (gz_set_have 0 g) /\ rw_cells psegsAS m p [C4 (wz h)] /\ rw_cells psegsAS m (p + 8) [C8 (wz nx)]
      /\ (forall a, ~ (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m (Mem.wa a) = m0 (Mem.wa a)).

  #[local] Abbreviation rdcA := rd_contractA.
  #[local] Abbreviation rdcBA := rd_contractBA.
  #[local] Abbreviation hpostA := rd_hpostA.

  Definition gz_avail_stmtSA : Prop :=
    forall p g a1 a2,
      rdcA GZAVAIL_DEPTH_SA GzReadP.GZAVAIL_TICKS_S AddrAS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) fst p g a1 a2
        (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g) (fun _ _ _ => True) GzReadP.no_buf (hpostA snd p).

  Definition gz_look_stmtSA : Prop :=
    forall p g a1 a2,
      rdcA GZLOOK_DEPTH_SA GzReadP.GZLOOK_TICKS_S AddrAS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        GzReadM.gz_rinv (fun _ _ _ => True) GzReadP.no_buf (hpostA snd p).

  Definition gz_decomp_out_stmtSA : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcA GZDECOMP_DEPTH_SA GzReadP.GZDECOMP_TICKS_S AddrAS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L _ => exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsAS m (p + 160) [C8 (wz (LibBlkMapA.ab3_addr k))] /\ rw_cells psegsAS m (p + 168) [C4 (wz (2 * gz_size g))])
        GzReadP.no_buf (hpostA snd p).

  Definition gz_fetch_stmtSA : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcA GZFETCH_DEPTH_SA GzReadP.GZFETCH_TICKS_S AddrAS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2 GzReadM.gz_rinv (fun _ _ _ => True) GzReadP.no_buf (hpostA snd p).
End GzReadSA.
