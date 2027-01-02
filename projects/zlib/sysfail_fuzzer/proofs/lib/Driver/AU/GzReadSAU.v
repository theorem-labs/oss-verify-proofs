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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section GzReadSAU.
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
   
  Variables GZAVAIL_DEPTH_SAU GZLOOK_DEPTH_SAU GZDECOMP_DEPTH_SAU GZFETCH_DEPTH_SAU GZREAD_DEPTH_SAU GZREADX_DEPTH_SAU
            GZLOAD_DEPTH_SAU GZSKIP_DEPTH_SAU : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.

   
  Definition repA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzStateAU.gzrepA gz_defrep gz_infrep m L p g.

  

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
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).

   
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
      (forall a, W a -> aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a) ->
      ImplA.implMDA RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 model d) st
        (fun r st' RNG' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ call_postA D sp tp L RNG LB LBL FK
                  (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B RNG'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
  Definition rd_contractBA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ _ m' L' => Q res m' L').

   
  Definition rd_hpostA {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> Prop :=
    fun res m' L' => repA m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res).
  

  Definition buf_preA (p : Z) (g : gzst) (b n : Z) : mem -> (N -> option ablk3) -> word -> Prop :=
    fun m L tp => (exists junk, rw_cells psegsAUS m b [CB (Z.to_nat n) junk])
      /\ (0 < n -> GzStateAU.blk_shA m b n)
      /\ forall a, GzReadP.in_buf b n a -> ~ gzfpA L p g a /\ ~ xsysA tp a.
  Definition buf_bytesA (b : Z) (bytes : list Z) (m' : mem) : Prop :=
    rw_cells psegsAUS m' b [CB (length bytes) (map (Z_to_bv 8) bytes)].
   
  Definition rep_hnA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (h nx : Z) : Prop :=
    exists m0, repA m0 L p (gz_set_have 0 g) /\ rw_cells psegsAUS m p [C4 (wz h)] /\ rw_cells psegsAUS m (p + 8) [C8 (wz nx)]
      /\ (forall a, ~ (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m (Mem.wa a) = m0 (Mem.wa a)).

  #[local] Abbreviation rdcA := rd_contractA.
  #[local] Abbreviation rdoA := rdo_contractA.
  #[local] Abbreviation rdcBA := rd_contractBA.
  #[local] Abbreviation hpostA := rd_hpostA.

  Definition gz_avail_stmtSAU : Prop :=
    forall p g a1 a2,
      rdcA GZAVAIL_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) fst
        p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g) (fun _ _ tp => errno_addrA tp mod 4 = 0)
        GzReadP.no_buf (hpostA snd p).

  Definition gz_look_stmtSAU : Prop :=
    forall p g a1 a2,
      rdcA GZLOOK_DEPTH_SAU GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g) (fun _ _ tp => errno_addrA tp mod 4 = 0) GzReadP.no_buf
        (hpostA snd p).

  Definition gz_decomp_out_stmtSAU : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcA GZDECOMP_DEPTH_SAU GzReadP.GZDECOMP_TICKS_S AddrAUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L tp => errno_addrA tp mod 4 = 0 /\ exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsAUS m (p + 160) [C8 (GzReadP.wz (LibBlkMapA.ab3_addr k))]
           /\ rw_cells psegsAUS m (p + 168) [C4 (GzReadP.wz (2 * gz_size g))])
        GzReadP.no_buf (hpostA snd p).

  Definition gz_fetch_stmtSAU : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rdcA GZFETCH_DEPTH_SAU GzReadP.GZFETCH_TICKS_S AddrAUS.f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2 (fun g => 0 < p /\ GzReadM.gz_rinv g) (fun _ _ tp => errno_addrA tp mod 4 = 0)
        GzReadP.no_buf (hpostA snd p).

  Definition gz_load_xhave_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) bo oo, gz_out g = Some (bo, oo) ->
      bv_unsigned a2 = 2 * gz_size g -> bv_unsigned a3 = p ->
      rdoA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)
                     (2 * gz_size g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ gz_how g = COPY /\ gz_have g = 0)
        (fun m L tp => (exists k, L bo = Some k /\ bv_unsigned a1 = LibBlkMapA.ab3_addr k
                          /\ rw_cells psegsAUS m (p + 8) [C8 (GzReadP.wz (LibBlkMapA.ab3_addr k))])
           /\ errno_addrA tp mod 4 = 0)
        GzReadP.no_buf
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1) in
           repA m' L' p g2 /\ GzReadM.gz_rhinv g2).

  Definition gz_load_A_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) b len hv, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      0 < len ->
      rdoA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load (fun hk => GzReadM.gz_load_m strerr gzerr hk g len)
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ GzReadM.gz_rhinv g)
        (fun m L tp => 0 < b /\ buf_preA p g b len m L tp /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 ->
                ~ gzfpA L p g a /\ ~ GzReadP.in_buf b len a /\ ~ xsysA tp a)
        (fun a => GzReadP.in_buf b len a \/ (hv <= a < hv + 4))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           repA m' L' p g' /\ GzReadM.gz_rhinv g' /\ buf_bytesA b bytes m'
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).

  Definition gz_load_in_A_stmtSAU : Prop :=
    forall p g (a1 a2 a3 : word) bi ii hv, gz_in g = Some (bi, ii) -> Z.of_nat (length ii) = gz_size g ->
      bv_unsigned a2 mod 4294967296 = gz_size g - gz_avail_in g ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> bv_unsigned a3 = hv ->
      rdoA GZLOAD_DEPTH_SAU GzReadP.GZAVAIL_TICKS_S AddrAUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk g (gz_size g - gz_avail_in g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => 0 < p /\ 0 < gz_size g)
        (fun m L tp => (exists k, L bi = Some k /\ bv_unsigned a1 = LibBlkMapA.ab3_addr k + gz_avail_in g
                          /\ rw_cells psegsAUS m (LibBlkMapA.ab3_addr k)
                               [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))])
           /\ errno_addrA tp mod 4 = 0
           /\ hv mod 4 = 0 /\ (exists w, rw_cells psegsAUS m hv [C4 w]) /\ GzStateAU.blk_shA m hv 4
           /\ forall a, hv <= a < hv + 4 -> ~ gzfpA L p g a /\ ~ xsysA tp a)
        (fun a => hv <= a < hv + 4)
        (fun r _ _ m' L' => let '(_, bytes, g1) := r in
           repA m' L' p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bytes)) g1)
           /\ (exists k, L' bi = Some k
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k)
                      [CB (Z.to_nat (gz_avail_in g)) (GzStateP.zbytes (firstn (Z.to_nat (gz_avail_in g)) ii))]
                 /\ rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k + gz_avail_in g) [CB (length bytes) (GzStateP.zbytes bytes)])
           /\ rw_cells psegsAUS m' hv [C4 (GzReadP.wz (Z.of_nat (length bytes)))]).
End GzReadSAU.
