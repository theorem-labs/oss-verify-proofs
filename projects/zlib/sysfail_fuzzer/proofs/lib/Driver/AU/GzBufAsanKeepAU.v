(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA ShadowA GzCallAU TrampSysStmt2SAU.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzBufAsanKeepAU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variables (img_lo img_hi : Z).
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

  #[local] Abbreviation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation str_keptA := (GzCallAU.gz_str_keptA sched_fp errno_addrA sys_fpA aclientS).

  

  Definition GZA_BUF_ASAN_KEEP : Prop :=
    forall (D TICKS : Z) (L : alayout) (RNG RNG' : footprint) (m m' : mem) (st st' : PStateA) (d d' : DSA)
           (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z)
           (X : Z -> Prop) (buf len : Z),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= D -> 0 <= len ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      str_keptA (GzCallAU.gz_blocksA LB LBL FK) sp tp buf len ->
      (buf < img_hi ->
       buf + len <= img_hi
       /\ forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
            (forall (LBs : list ablock) (s : Z),
               aclientS LBs s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
            \/ (forall mm : mem, glob_shzS mm ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at psegsS mm
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a) 1)) ->
      (forall x, buf <= x < buf + len -> ~ X x) ->
      (forall a, X a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng a 1) ->
      TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA m' RNG' buf len.
End GzBufAsanKeepAU.
