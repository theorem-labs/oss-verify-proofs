(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU.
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

Section GzSeekSAU.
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
   
  Variable LOCPS : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
   
  Variable RESV : list (Z * Z).
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables (GZREWIND_STACK_SAU GZSEEK64_STACK_SAU GZSEEK_STACK_SAU : Z).

  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation whinvA := (GzCallAU.gz_whinvA psegsAUS).

   
  Definition seek_repA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g.

   
  Definition gzrewind_zA (g : gzst) : DSA -> Monad.M PStateA ((Z * gzst) * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzrewind_m hk g).
  Definition gzseek64_zA (g : gzst) (offset whence : Z) : DSA -> Monad.M PStateA ((Z * gzst) * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzseek64_m hk g offset whence).
  Definition gzseek_zA (g : gzst) (offset whence : Z) : DSA -> Monad.M PStateA ((Z * gzst) * DSA) :=
    ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzSeekM.gzseek_m hk g offset whence).

  

  Definition gz_seek_preA (D TICKS : Z) (a0 ra : word) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (sp tp : word) (fc : bv 32) (lo B : Z)
      : Prop :=
    bv_unsigned a0 = p
    /\ 0 < p
    /\ seek_repA m (bmapA (DState.d_blocks d) LBL) p g
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL
    /\ (gz_mode g = GZ_READ -> GzReadM.gz_rhinv g)
    /\ (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ whinvA m (bmapA (DState.d_blocks d) LBL) p g)
    /\ call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.

  

  Definition gz_seek_postA (D : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (L : alayout) (RNG : footprint) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (lo p : Z) (g : gzst)
      (m : mem) (B : Z)
      : ((Z * gzst) * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ call_postA D sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st' d' m' LBL'
           fc' B RNG'
      /\ seek_repA m' (bmapA (DState.d_blocks d') LBL') p g'
      /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g' LBL'
      /\ GzCallAU.gz_lkeepA d d' LBL LBL'
      /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g')
      /\ (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ whinvA m' (bmapA (DState.d_blocks d') LBL') p g').

   
  Definition gzrewind_spec_sAU_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
           (p : Z) (g : gzst) (lo B : Z),
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      gz_seek_preA GZREWIND_STACK_SAU GzSeekPS.GZSEEK_TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
      ImplA.implMDA RNG (gzrewind_zA g d) st
        (gz_seek_postA GZREWIND_STACK_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).

   
  Definition gzseek64_spec_sAU_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
           (p : Z) (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      gz_seek_preA GZSEEK64_STACK_SAU GzSeekPS.GZSEEK_TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      ImplA.implMDA RNG (gzseek64_zA g offset whence d) st
        (gz_seek_postA GZSEEK64_STACK_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzseek64) fc None m (seg_rom psegsAUS)).

   
  Definition gzseek_spec_sAU_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
           (p : Z) (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      gz_seek_preA GZSEEK_STACK_SAU GzSeekPS.GZSEEK_TICKS a0 ra L RNG m st d LB LBL FK p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      ImplA.implMDA RNG (gzseek_zA g offset whence d) st
        (gz_seek_postA GZSEEK_STACK_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzseek) fc None m (seg_rom psegsAUS)).
End GzSeekSAU.
