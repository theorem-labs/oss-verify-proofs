(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeMemoryAU.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzWriteRun LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AFake_iface.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU.
#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
Local Notation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
Local Notation stk_shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0.
Local Notation stk_shw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Section CharNativeFrameRulesAU.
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
  #[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
  #[local] Notation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  Variables top fake: Z.
  Definition gz_fk_okA (L : alayout) (lo sp : Z) (W : list (Z * Z)) : Prop :=
    lo+4096<=top /\ top<=sp-96 /\ sp<2^47 /\ top mod 8=0 /\
    W=CharNativeMemoryAU.entered (al_fake L) lo sp top fake.
  Definition GZA_RAUXV_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (B : Z),
      rauxv_okA m B -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 -> sp <= B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> rauxv_okA m' B.
  
  Definition GZA_SCHED_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (d : DSA),
      sched_rep m d -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> sched_rep m' d.
  
  Definition GZA_SYS_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (z : SysState.sysS),
      sys_cellsA m z -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> sys_cellsA m' z.
  
  Definition GZA_ERRNO_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp errv : word),
      rw_cells psegsAUS m (errno_addrA tp) [C4 errv] -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> tp = Z_to_bv 64 RATPA ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      rw_cells psegsAUS m' (errno_addrA tp) [C4 errv].
  
  Definition GZA_RT_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      rt_cellsS m -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> rt_cellsS m'.
  
  Definition GZA_GLOB_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      glob_shzS m -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W -> glob_shzS m'.
  
  Definition GZA_STKSH_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (q D : Z),
      stk_shz0 psegsAUS m q D -> stk_shw psegsAUS m q D -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> lo <= q - D -> q <= (if fake=?0 then top-64 else top) -> 0<D ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      stk_shz0 psegsAUS m' q D /\ stk_shw psegsAUS m' q D.
  
  Definition GZA_LOCALE_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      GzLocaleP.LOCALE_OK psegsAUS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      GzLocaleP.LOCALE_OK psegsAUS m' (Z_to_bv 64 RATPA).

  
End CharNativeFrameRulesAU.
