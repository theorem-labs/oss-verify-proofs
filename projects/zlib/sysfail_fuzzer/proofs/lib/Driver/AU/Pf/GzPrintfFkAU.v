(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a CalleeIF6a.
Import ListNotations.
Open Scope Z_scope.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzDpostSeqAU GzWriteDSAU GzVprintfSAU GzPrintfSwAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA FrameOccA Segs6a.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
Local Notation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
Local Notation stk_shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0.
Local Notation stk_shw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw.
Local Notation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
Local Notation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
Local Notation nshz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
Local Notation shbase_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok.
Local Notation shz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz.
Local Notation in_block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block.
Local Notation in_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake.
Local Notation lb_remove := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Local Notation zapart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart.
Local Notation amem_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
 
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzPrintfFkAU.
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
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).

  #[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
  #[local] Notation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  #[local] Notation GZPRINTF_D :=
    (GzPrintfSwAU.GZPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation GZV_D :=
    (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).

   
  Definition gz_fk_okA (L : alayout) (lo sp : Z) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ (al_fake L <= fst iv /\ snd iv <= al_fake L + FAKESZ)
                      \/ (shadow_of (al_fake L) <= fst iv /\ snd iv <= shadow_of (al_fake L) + FAKESZ / 8)) W.
   
  Definition gz_fkl_okA (LBs : list ablock) (lo sp : Z) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ exists (c F N : Z), In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N) LBs
                           /\ ((F <= fst iv /\ snd iv <= F + N) \/ (shadow_of F <= fst iv /\ snd iv <= shadow_of F + N / 8))) W.

   
  Definition GZA_AHEAP_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fkl_okA LBs lo sp W -> AHEAPS L RNG s LBs m'.
   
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
           (W : list (Z * Z)) (D : Z),
      stk_shz0 psegsAUS m sp D -> stk_shw psegsAUS m sp D -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> lo <= sp - D ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      stk_shz0 psegsAUS m' sp D /\ stk_shw psegsAUS m' sp D.
   
  Definition GZA_LOCALE_FKWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      GzLocaleP.LOCALE_OK psegsAUS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo sp W ->
      GzLocaleP.LOCALE_OK psegsAUS m' (Z_to_bv 64 RATPA).

   
  Definition gzprintf_fk_pushA_stmt : Prop :=
    forall (L : alayout) (RNG : footprint) (m m0 m1 m2 : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (ra ra' sp sq tp : word) (fc : bv 32) (lo B F : Z) (W0 W1 : list (Z * Z)),
      cpreA GZPRINTF_D GzVprintfSAU.GZVPRINTF_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
      bv_unsigned sp - (GzWriteDSAU.GZPRINTF_FRAME_AU + 16) <= bv_unsigned sq -> bv_unsigned sq <= bv_unsigned sp ->
      bv_unsigned sq mod 16 = 0 -> 0 < GZV_D ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W0 m m0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m0 ->
      GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sq) (bv_unsigned sp) (fun _ => False) W0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m0 -> stk psegsAUS m0 lo (bv_unsigned sp) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out (bv_unsigned sq) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m0 m1 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep (blocksA LB LBL FK) m0 m1 ->
      (forall x, m0 x <> None -> m1 x <> None) ->
      stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (bv_unsigned sq) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 ->
      0 < F ->
      F mod 64 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F ->
      F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
      AHEAPS L RNG (psa_m st) (FKBo 0 F :: (blocksA LB LBL FK)) m1 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m1 m2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m2 ->
      gz_fk_okA L (bv_unsigned sq) (bv_unsigned sp) W1 ->
      gz_fkl_okA [FKBo 0 F] (bv_unsigned sq) (bv_unsigned sp) W1 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp) ->
      bv_unsigned ra' mod 2 = 0 ->
      cpreA GZV_D GzVprintfSAU.GZVPRINTF_TICKS_A L RNG m2 st d LB LBL (FK ++ [FKBo 0 F]) ra' sq tp fc lo B.

   
  Definition gzprintf_fk_popA_stmt : Prop :=
    forall (L : alayout) (RNG RNG' : footprint) (m m0 m1 m2 m3 m4 : mem) (st st' : PStateA) (d d' : DSA)
           (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp sq tp : word) (fc fc' : bv 32) (lo B F : Z)
           (Xk X : Z -> Prop) (W0 W1 W2 : list (Z * Z)),
      cpreA GZPRINTF_D GzVprintfSAU.GZVPRINTF_TICKS_A L RNG m st d LB LBL FK ra sp tp fc lo B ->
      bv_unsigned sp - (GzWriteDSAU.GZPRINTF_FRAME_AU + 16) <= bv_unsigned sq -> bv_unsigned sq <= bv_unsigned sp ->
      bv_unsigned sq mod 16 = 0 -> 0 < GZV_D ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W0 m m0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m0 ->
      GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sq) (bv_unsigned sp) (fun _ => False) W0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m0 -> stk psegsAUS m0 lo (bv_unsigned sp) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out (bv_unsigned sq) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK) m0 m1 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep (blocksA LB LBL FK) m0 m1 ->
      (forall x, m0 x <> None -> m1 x <> None) ->
      stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 (bv_unsigned sq) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 ->
      0 < F ->
      F mod 64 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F ->
      F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
      AHEAPS L RNG (psa_m st) (FKBo 0 F :: (blocksA LB LBL FK)) m1 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m1 m2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m1 m2 ->
      gz_fk_okA L (bv_unsigned sq) (bv_unsigned sp) W1 ->
      gz_fkl_okA [FKBo 0 F] (bv_unsigned sq) (bv_unsigned sp) W1 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp) ->
       
      cpostA GZV_D sq tp L RNG LB LBL (FK ++ [FKBo 0 F]) Xk lo m2 st' d' m3 LBL' fc' B RNG' ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0); (shadow_of F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 / 8); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F, 1)] m3 m4 ->
      (forall x, m3 x <> None -> m4 x <> None) ->
      m4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F)) = Some (Z_to_bv 8 0) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m3 m4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m4 -> gz_fk_okA L (bv_unsigned sq) (bv_unsigned sp) W2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m4 -> stk psegsAUS m4 (bv_unsigned sq) (bv_unsigned sp) ->
      (forall a, Xk a -> X a \/ (bv_unsigned sq <= a < bv_unsigned sp)) ->
      (forall a, bv_unsigned sp - GZPRINTF_D <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
      cpostA GZPRINTF_D sp tp L RNG LB LBL FK X lo m st' d' m4 LBL' fc' B RNG'.

   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOCALE : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis FK_AHEAP : GZA_AHEAP_FKWR.
  Hypothesis FK_RAUXV : GZA_RAUXV_FKWR.
  Hypothesis FK_SCHED : GZA_SCHED_FKWR.
  Hypothesis FK_SYS : GZA_SYS_FKWR.
  Hypothesis FK_ERRNO : GZA_ERRNO_FKWR.
  Hypothesis FK_RT : GZA_RT_FKWR.
  Hypothesis FK_GLOB : GZA_GLOB_FKWR.
  Hypothesis FK_STKSH : GZA_STKSH_FKWR.
  Hypothesis FK_LOCALE : GZA_LOCALE_FKWR.
  Hypothesis H_APERM : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs LBs' : list ablock) (m : mem),
    Permutation.Permutation LBs LBs' -> AHEAPS L RNG s LBs m -> AHEAPS L RNG s LBs' m.

   
  Lemma wmono_of_mappedA : forall m m' : mem, (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m'.
  Proof.
    intros m m' H x Hx. unfold wview in *.
    destruct (m' x) eqn:E2; [discriminate|].
    destruct (m x) eqn:E1; [exfalso; apply (H x); [rewrite E1; discriminate | exact E2] | exact Hx].
  Qed.

   
  Lemma stk_monoA : forall (m m' : mem) lo hi, (forall x, m x <> None -> m' x <> None) ->
    stk psegsAUS m lo hi -> stk psegsAUS m' lo hi.
  Proof.
    intros m m' lo hi H (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|].
    assert (MR : forall x, (exists b, Mem.mrd psegsAUS m x = Some b) -> exists b, Mem.mrd psegsAUS m' x = Some b).
    { intros x [b0 Rb]. unfold Mem.mrd in *.
      destruct (m' x) as [b1|] eqn:E2; [exists b1; reflexivity|].
      destruct (m x) as [b2|] eqn:E1; [exfalso; apply (H x); congruence | exists b0; exact Rb]. }
    intros a Ha. destruct (S2 a Ha) as [W R]. split; [exact (wmono_of_mappedA m m' H _ W) | exact (MR _ R)].
  Qed.

  

  Lemma fk_pre_keepA : forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK FK' : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (W : list (Z * Z)),
    cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo (bv_unsigned sp) W ->
    AHEAPS L RNG (psa_m st) (blocksA LB LBL FK') m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    cpreA D TICKS L RNG m' st d LB LBL FK' ra sp tp fc lo B.
  Proof.
    intros D TICKS L RNG m m' st d LB LBL FK FK' ra sp tp fc lo B W Hpre MU WM OK AH' MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    pose proof (L2 _ _ _ _ _ P7) as EC.
    set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    destruct (FK_STKSH L RNG _ _ m m' lo spz W D P13 P14 P1 P9 S47 LD MU WM OK) as [E1 E2].
    assert (SC1 : sys_cellsA m' (DslZlibS.zt_sys (DState.d_t d)))
      by exact (FK_SYS L RNG _ _ m m' lo spz W _ SC P1 P9 S47 MU WM OK).
    assert (EC1 : rw_cells psegsAUS m' (errno_addrA tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))])
      by exact (FK_ERRNO L RNG _ _ m m' lo spz W tp _ EC P1 P9 S47 X1 MU WM OK).
    assert (LOC1 : GzLocaleP.LOCALE_OK psegsAUS m' tp).
    { rewrite X1 in *. exact (FK_LOCALE L RNG _ _ m m' lo spz W X6 P1 P9 S47 MU WM OK). }
    split.
    - split; [exact AH'|]. split; [exact P2|]. split; [exact P3|].
      split; [exact (FK_RAUXV L RNG _ _ m m' lo spz W B P4 P1 P9 S47 P5 MU WM OK)|]. split; [exact P5|].
      split; [exact (N_SYS D D m m' _ _ sp tp lo P6 SC1 ST' MI' ltac:(lia))|].
      split; [exact (N_ERRNO D D m m' sp tp _ _ P7 EC1 ltac:(lia))|].
      split; [exact (FK_SCHED L RNG _ _ m m' lo spz W d P8 P1 P9 S47 MU WM OK)|]. split; [exact P9|].
      split; [exact MI'|].
      split; [exact (FK_RT L RNG _ _ m m' lo spz W P11 P1 P9 S47 MU WM OK)|].
      split; [exact (FK_GLOB L RNG _ _ m m' lo spz W P12 P1 P9 S47 MU WM OK)|].
      split; [exact E1|]. split; [exact E2|]. split; [exact P15 | exact P16].
    - split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
      split; [exact LOC1|]. exact (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 X14))))))).
  Qed.

   
  Lemma stk_of_shokA : forall (m : mem) a n sp D, a = sp - D -> n = D ->
    GzDpostSeqAU.shok psegsAUS m a n -> stk_shz0 psegsAUS m sp D /\ stk_shw psegsAUS m sp D.
  Proof. intros m a n sp D -> -> [Z0 W0]. split; [exact Z0 | exact W0]. Qed.

  Lemma shok_of_stkA : forall (m : mem) sp D a n, a = sp - D -> n = D ->
    stk_shz0 psegsAUS m sp D -> stk_shw psegsAUS m sp D -> GzDpostSeqAU.shok psegsAUS m a n.
  Proof. intros m sp D a n -> -> Z0 W0. split; [exact Z0 | exact W0]. Qed.

  

  Lemma fk_pre_keep_hiA : forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK FK' : list ablock) (ra sp tp : word) (fc : bv 32) (lo B spc : Z) (W : list (Z * Z)),
    cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < D -> bv_unsigned sp <= spc -> spc <= B -> spc <= 2 ^ 47 ->
    GzDpostSeqAU.shok psegsAUS m (bv_unsigned sp - D) (spc - (bv_unsigned sp - D)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> gz_fk_okA L lo spc W ->
    AHEAPS L RNG (psa_m st) (blocksA LB LBL FK') m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    cpreA D TICKS L RNG m' st d LB LBL FK' ra sp tp fc lo B
    /\ GzDpostSeqAU.shok psegsAUS m' (bv_unsigned sp - D) (spc - (bv_unsigned sp - D)).
  Proof.
    intros D TICKS L RNG m m' st d LB LBL FK FK' ra sp tp fc lo B spc W Hpre HD HSC HSB HS47 SK MU WM OK AH' MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    pose proof (L2 _ _ _ _ _ P7) as EC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    assert (P9' : ATOP + 4096 <= lo) by exact P9.
    set (spz := bv_unsigned sp) in *.
    destruct (stk_of_shokA m (spz - D) (spc - (spz - D)) spc (spc - (spz - D)) ltac:(lia) eq_refl SK) as [K1 K2].
    destruct (FK_STKSH L RNG _ _ m m' lo spc W (spc - (spz - D)) K1 K2 P1 P9 HS47 ltac:(lia) MU WM OK) as [E1 E2].
    pose proof (shok_of_stkA m' spc (spc - (spz - D)) (spz - D) (spc - (spz - D)) ltac:(lia) eq_refl E1 E2) as SK'.
    destruct (GzDpostSeqAU.shok_sub psegsAUS m' (spz - D) (spc - (spz - D)) (spz - D) D SK' ltac:(lia) ltac:(lia) HD
                ltac:(lia)) as [Z' W'].
    assert (SC1 : sys_cellsA m' (DslZlibS.zt_sys (DState.d_t d)))
      by exact (FK_SYS L RNG _ _ m m' lo spc W _ SC P1 P9 HS47 MU WM OK).
    assert (EC1 : rw_cells psegsAUS m' (errno_addrA tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))])
      by exact (FK_ERRNO L RNG _ _ m m' lo spc W tp _ EC P1 P9 HS47 X1 MU WM OK).
    assert (LOC1 : GzLocaleP.LOCALE_OK psegsAUS m' tp).
    { rewrite X1 in *. exact (FK_LOCALE L RNG _ _ m m' lo spc W X6 P1 P9 HS47 MU WM OK). }
    split; [| exact SK'].
    split.
    - split; [exact AH'|]. split; [exact P2|]. split; [exact P3|].
      split; [exact (FK_RAUXV L RNG _ _ m m' lo spc W B P4 P1 P9 HS47 HSB MU WM OK)|]. split; [exact P5|].
      split; [exact (N_SYS D D m m' _ _ sp tp lo P6 SC1 ST' MI' ltac:(lia))|].
      split; [exact (N_ERRNO D D m m' sp tp _ _ P7 EC1 ltac:(lia))|].
      split; [exact (FK_SCHED L RNG _ _ m m' lo spc W d P8 P1 P9 HS47 MU WM OK)|]. split; [exact P9|].
      split; [exact MI'|].
      split; [exact (FK_RT L RNG _ _ m m' lo spc W P11 P1 P9 HS47 MU WM OK)|].
      split; [exact (FK_GLOB L RNG _ _ m m' lo spc W P12 P1 P9 HS47 MU WM OK)|].
      split; [exact Z'|]. split; [exact W'|]. split; [exact P15 | exact P16].
    - split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5|].
      split; [exact LOC1|]. exact (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 X14))))))).
  Qed.

  

  Lemma sm_munchA : forall (L : alayout) (m0 m1 : mem) (q : Z),
    0 <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out L
       ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK)
      m0 m1 ->
    stk_shz0 psegsAUS m0 q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    stk_shz0 psegsAUS m1 q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(al_fake L, al_fake L + FAKESZ); (shadow_of (al_fake L), shadow_of (al_fake L) + FAKESZ / 8);
                 (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK, q)] m0 m1.
  Proof.
    intros L m0 m1 q HQ AG Z0 Z1 x Hout.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    pose proof (bv_unsigned_in_range _ x) as XR. unfold bv_modulus in XR.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hout. destruct Hout as (O1 & O2 & O3 & _).
    destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of (q - 4096))) as [Lx | Lx];
      [| destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of (q - 4096) + Z.of_nat (nshz (q - 4096) 4096))) as [Hx | Hx]].
    - apply AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out. cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      intros [H1 | [H2 | [H3 | [H4 | []]]]].
      + exact (O1 H1).
      + exact (O2 H2).
      + apply O3. lia.
      + lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro, Mem.bytes_at in Z0, Z1.
      destruct Z0 as (_ & _ & R0). destruct Z1 as (_ & _ & R1).
      assert (Hi : (Z.to_nat (bv_unsigned x - shadow_of (q - 4096)) < nshz (q - 4096) 4096)%nat).
      { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
      assert (Hl : (Z.to_nat (bv_unsigned x - shadow_of (q - 4096))
                    < length (repeat (Z_to_bv 8 0) (nshz (q - 4096) 4096)))%nat)
        by (rewrite repeat_length; exact Hi).
      specialize (R0 _ Hl). specialize (R1 _ Hl).
      rewrite nth_error_repeat in R0 by exact Hi. rewrite nth_error_repeat in R1 by exact Hi.
      assert (EX : Mem.wa (shadow_of (q - 4096) + Z.of_nat (Z.to_nat (bv_unsigned x - shadow_of (q - 4096)))) = x).
      { rewrite Z2Nat.id by lia.
        replace (shadow_of (q - 4096) + (bv_unsigned x - shadow_of (q - 4096))) with (bv_unsigned x) by lia.
        unfold Mem.wa. apply Z_to_bv_bv_unsigned. }
      rewrite EX in R0, R1.
      assert (OUT : bv_unsigned x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= bv_unsigned x).
      { right. assert (IH : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
          by (apply Z.leb_le; vm_compute; reflexivity).
        assert (SS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= shadow_of (q - 4096)).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
          pose proof (proj2 (Z.shiftr_nonneg (q - 4096) 3) HQ). lia. }
        lia. }
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.ref_mrd_overlay m0 x OUT) in R0.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.ref_mrd_overlay m1 x OUT) in R1.
      congruence.
    - apply AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out. cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
      intros [H1 | [H2 | [H3 | [H4 | []]]]].
      + exact (O1 H1).
      + exact (O2 H2).
      + apply O3. lia.
      + lia.
  Qed.

   
  Lemma fkl_consA : forall (x : ablock) (l : list ablock) (lo sp : Z) (W : list (Z * Z)),
    gz_fkl_okA [x] lo sp W -> gz_fkl_okA (x :: l) lo sp W.
  Proof.
    intros x l lo sp W H. unfold gz_fkl_okA in *. eapply Forall_impl; [| exact H].
    intros iv [Hs | (c & F & N & HIn & Hw)]; [left; exact Hs | right].
    exists c, F, N. split; [| exact Hw]. destruct HIn as [E | []]. left. exact E.
  Qed.

   
  Lemma gzprintf_fk_pushA : gzprintf_fk_pushA_stmt.
  Proof.
    intros L RNG m m0 m1 m2 st d LB LBL FK ra ra' sp sq tp fc lo B F W0 W1 Hpre HQ1 HQ2 HQ16 HD0 MU0 WM0 WF0 MI0 ST0
      AGs FKK MAPs SZs MIs F0 F64 ABLK FB1 FB2 AHs MU1 WM1 FK1 FKL1 MI2 ST2 HRA.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    assert (P9' : ATOP + 4096 <= lo) by exact P9.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    set (q := bv_unsigned sq) in *. set (spz := bv_unsigned sp) in *.
    set (GD := GZV_D) in *.
    assert (HMX : GZPRINTF_D = GzWriteDSAU.GZPRINTF_FRAME_AU + 16 + Z.max 4096 GD) by reflexivity.
    pose proof (Z.le_max_l 4096 GD) as MXL.
    pose proof (Z.le_max_r 4096 GD) as MXR.
    set (MX := Z.max 4096 GD) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
     
    pose proof (@GzDpostSeqAU.gz_call_pre_push_wA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                  errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                  W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOCALE L1 L2 W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO
                  GZPRINTF_D GzVprintfSAU.GZVPRINTF_TICKS_A GD GzVprintfSAU.GZVPRINTF_TICKS_A L RNG m m0 st d LB LBL FK ra ra' sp
                  tp fc q lo B (fun _ => False) W0 Hpre HD0 ltac:(lia) HQ2 ltac:(lia) ltac:(Z.div_mod_to_equations; lia)
                  (Z.le_refl _) HRA MU0 WM0 WF0 MI0 ST0) as PRE0.
    replace (Z_to_bv 64 q) with sq in PRE0
      by (unfold q; first [apply Z_to_bv_bv_unsigned | symmetry; apply Z_to_bv_bv_unsigned]).
     
    assert (SHm : GzDpostSeqAU.shok psegsAUS m (q - MX) (spz - (q - MX))).
    { apply (GzDpostSeqAU.shok_sub psegsAUS m (spz - GZPRINTF_D) GZPRINTF_D (q - MX) (spz - (q - MX))
               (shok_of_stkA m spz GZPRINTF_D _ _ eq_refl eq_refl P13 P14)); lia. }
    destruct (stk_of_shokA m (q - MX) (spz - (q - MX)) spz (spz - (q - MX)) ltac:(lia) eq_refl SHm) as [K1 K2].
    destruct (W_STKSH L RNG _ _ m m0 lo spz W0 (spz - (q - MX)) K1 K2 P1 P9 S47 ltac:(lia) MU0 WM0
                (GzDpostSeqAU.wfx_wr_okA _ lo q spz (fun _ => False) W0 ltac:(lia) WF0)) as [K1' K2'].
    pose proof (shok_of_stkA m0 spz (spz - (q - MX)) (q - MX) (spz - (q - MX)) ltac:(lia) eq_refl K1' K2') as SH0.
     
    set (Ws := [(al_fake L, al_fake L + FAKESZ); (shadow_of (al_fake L), shadow_of (al_fake L) + FAKESZ / 8);
                (q - 4096, q)]).
    pose proof (GzDpostSeqAU.shok_sub psegsAUS m0 (q - MX) (spz - (q - MX)) (q - 4096) 4096 SH0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [ZZ _].
    assert (MUs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch Ws m0 m1).
    { apply sm_munchA;
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK; lia | exact AGs | exact ZZ | exact SZs]. }
    pose proof (wmono_of_mappedA m0 m1 MAPs) as WMs.
    assert (AH1 : AHEAPS L RNG (psa_m st) (blocksA LB LBL (FK ++ [FKBo 0 F])) m1).
    { apply (H_APERM _ _ _ (FKBo 0 F :: blocksA LB LBL FK)); [| exact AHs].
      unfold GzCallAU.gz_blocksA. rewrite app_assoc. apply Permutation.Permutation_cons_append. }
    assert (OKs_lo_q : gz_fk_okA L lo q Ws).
    { unfold gz_fk_okA, Ws.
      apply Forall_cons; [right; left; cbn [fst snd]; lia |].
      apply Forall_cons; [right; right; cbn [fst snd]; lia |].
      apply Forall_cons; [left; cbn [fst snd]; lia | apply Forall_nil]. }
    assert (OKs_lo_sp : gz_fk_okA L lo spz Ws).
    { unfold gz_fk_okA, Ws.
      apply Forall_cons; [right; left; cbn [fst snd]; lia |].
      apply Forall_cons; [right; right; cbn [fst snd]; lia |].
      apply Forall_cons; [left; cbn [fst snd]; lia | apply Forall_nil]. }
    pose proof (stk_monoA m0 m1 lo q MAPs (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m0 lo q spz ST0 ltac:(lia)))) as ST1q.
    pose proof (fk_pre_keepA GD _ L RNG m0 m1 st d LB LBL FK (FK ++ [FKBo 0 F]) ra' sq tp fc lo B Ws PRE0 MUs WMs
                  OKs_lo_q AH1 MIs ST1q) as PRE1.
     
    destruct (stk_of_shokA m0 (q - MX) (spz - (q - MX)) spz (spz - (q - MX)) ltac:(lia) eq_refl SH0) as [K3 K4].
    destruct (FK_STKSH L RNG _ _ m0 m1 lo spz Ws (spz - (q - MX)) K3 K4 (proj1 (proj1 PRE0)) P9 S47 ltac:(lia) MUs WMs OKs_lo_sp)
      as [K3' K4'].
    pose proof (shok_of_stkA m1 spz (spz - (q - MX)) (q - MX) (spz - (q - MX)) ltac:(lia) eq_refl K3' K4') as SH1.
    pose proof (GzDpostSeqAU.shok_sub psegsAUS m1 (q - MX) (spz - (q - MX)) (q - GD) (spz - (q - GD)) SH1
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as SH1'.
     
    assert (AH2 : AHEAPS L RNG (psa_m st) (blocksA LB LBL (FK ++ [FKBo 0 F])) m2).
    { apply (H_APERM _ _ _ (FKBo 0 F :: blocksA LB LBL FK)).
      - unfold GzCallAU.gz_blocksA. rewrite app_assoc. apply Permutation.Permutation_cons_append.
      - exact (FK_AHEAP L RNG _ _ m1 m2 q spz W1 AHs ltac:(lia) S47 MU1 WM1
                 (fkl_consA (FKBo 0 F) (blocksA LB LBL FK) q spz W1 FKL1)). }
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m2 lo q spz ST2 ltac:(lia))) as ST2q.
    destruct (fk_pre_keep_hiA GD _ L RNG m1 m2 st d LB LBL (FK ++ [FKBo 0 F]) (FK ++ [FKBo 0 F]) ra' sq tp fc lo B spz W1
                PRE1 HD0 HQ2 P5 S47 SH1' MU1 WM1
                ltac:(unfold gz_fk_okA in *; eapply Forall_impl; [| exact FK1]; cbn; intros iv Hiv; lia)
                AH2 MI2 ST2q) as [PRE2 _].
    exact PRE2.
  Qed.

   
  

  Definition GZA_FK_DISJ : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (c F N : Z) (b : ablock),
      AHEAPS L RNG s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N :: LBs) m -> In b LBs ->
      (F + N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b).

   
  Lemma shadow_off_ablkA : forall lo hi a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk lo hi -> 0 <= a < 2 ^ 47 -> ~ (lo <= shadow_of a < hi).
  Proof.
    intros lo hi a HB HA.
    assert (E : shadow_of a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad a).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. lia. }
    rewrite E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.shad_in_band a HA) as [B1 B2].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_clear_band lo hi _ HB). lia.
  Qed.

  Lemma shadow_of_add8A : forall x k, shadow_of (x + 8 * k) = shadow_of x + k.
  Proof.
    intros x k. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite (Z.mul_comm 8 k), Z.div_add by lia. lia.
  Qed.

   
  Lemma shadow_of_monoA : forall x y, x <= y -> shadow_of x <= shadow_of y.
  Proof.
    intros x y H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    pose proof (Z.div_le_mono x y 8 ltac:(lia) H). lia.
  Qed.

  Lemma shadow_of_addA : forall x n, 0 <= n -> shadow_of x + n / 8 <= shadow_of (x + n).
  Proof.
    intros x n Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (x / 8 + n / 8 <= (x + n) / 8) by (Z.div_mod_to_equations; lia). lia.
  Qed.

   
  Lemma shadow_of_granuleA : forall F N a, F mod 8 = 0 -> N mod 8 = 0 ->
    shadow_of F <= shadow_of a < shadow_of F + N / 8 -> F <= a < F + N.
  Proof.
    intros F N a HF HN H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of in H.
    rewrite !Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in H.
    Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma munch_of_agree_outA : forall (R : list (Z * Z)) (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out R m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (map (fun p => (fst p, fst p + snd p)) R) m m'.
  Proof.
    intros R m m' AG x Hx. apply AG. clear AG.
    induction R as [| [l n] R IH]; cbn [map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside fst snd] in Hx |- *;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    - tauto.
    - destruct Hx as [H1 H2]. intros [H | H]; [exact (H1 H) | exact (IH H2 H)].
  Qed.

  

  Hypothesis A_BELOW : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis A_FK : @GzCallAU.GZA_APRES_FK rc psegsAUS AHEAPS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis A_WR : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_CLIENT : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis A_CSTKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis A_XSYS : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis H_FFLAG : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (c F N : Z),
    AHEAPS L RNG s LBs m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N) LBs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)]
    /\ rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F) 1
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1 <= ATOP
    /\ (forall b, In b LBs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 4096 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 <= F
    /\ F + N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
  Hypothesis H_FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPS.
  Hypothesis FK_DISJ : GZA_FK_DISJ.

  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).

  Lemma fsize0A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 = 64.
  Proof. reflexivity. Qed.

  Lemma outside_appA : forall (W W' : list (Z * Z)) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (W ++ W') x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W' x.
  Proof.
    induction W as [| [l h] W IH]; intros W' x H; cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in *; [split; [exact I | exact H]|].
    destruct H as [H1 H2]. destruct (IH W' x H2) as [A B]. exact (conj (conj H1 A) B).
  Qed.

  Lemma munch_appA : forall (W W' : list (Z * Z)) (m m1 m2 : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W' m1 m2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (W ++ W') m m2.
  Proof.
    intros W W' m m1 m2 M1 M2 x Hx. destruct (outside_appA W W' _ Hx) as [A B]. rewrite (M2 x B). exact (M1 x A).
  Qed.

   
  Lemma shwin_repA : forall F n a, shadow_of F <= a < shadow_of F + n -> exists y, F <= y < F + 8 * n /\ a = shadow_of y.
  Proof. intros F n a H. exists (F + 8 * (a - shadow_of F)). rewrite shadow_of_add8A. split; lia. Qed.

   
  Lemma shadow_lowA : forall a, 0 <= a < 2 ^ 47 -> shadow_of a < ATOP.
  Proof.
    intros a Ha. pose proof (@ATOP_range rc) as [AR _].
    assert (I44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + 2 ^ 44 <= ATOP_MIN) by (vm_compute; discriminate).
    assert (P47 : 2 ^ 47 = 8 * 2 ^ 44) by reflexivity.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (a / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia). lia.
  Qed.

  

  Lemma fk_keep_outA : forall L RNG s LBs m F a,
    AHEAPS L RNG s (FKBo 0 F :: LBs) m -> F mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LBs a \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LBs a' /\ a = shadow_of a') ->
    a < ATOP /\ ~ (F <= a < F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0)
    /\ ~ (shadow_of F <= a < shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 / 8).
  Proof.
    intros L RNG s LBs m F a AH F64 ABLK H. rewrite fsize0A in AH, ABLK |- *. change (64 / 8) with 8.
    pose proof (@ATOP_range rc) as [_ AR2].
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ ABLK) as (FL1 & FL2 & FL3 & FL4).
    destruct H as [(b & Hb & Ha) | (a' & (cl & A & n & Hb & Ha') & ->)].
    - destruct (FK_DISJ L RNG s LBs m 0 F _ b AH Hb) as [C1 C2].
      destruct (A_BELOW L RNG s _ m b AH (or_intror Hb)) as (B1 & B2 & B3).
      split; [lia|]. split; [lia|].
      intros Hs. destruct (shwin_repA F 8 a Hs) as (y & Hy & ->).
      apply (shadow_off_ablkA _ _ y C2); lia.
    - destruct (FK_DISJ L RNG s LBs m 0 F _ _ AH Hb) as [C1 C2].
      destruct (A_BELOW L RNG s _ m _ AH (or_intror Hb)) as (B1 & B2 & B3).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in C1, C2, B1, B2, B3.
      split; [apply shadow_lowA; lia|]. split.
      + apply (shadow_off_ablkA F (F + 64) a' ABLK). lia.
      + intros Hs.
        pose proof (shadow_of_granuleA F 64 a' ltac:(Z.div_mod_to_equations; lia) eq_refl Hs) as G. lia.
  Qed.

   
  Lemma outside_fkl1A : forall (F lo sp a : Z) (W : list (Z * Z)), gz_fkl_okA [FKBo 0 F] lo sp W ->
    ~ (lo <= a < sp) -> ~ (F <= a < F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) ->
    ~ (shadow_of F <= a < shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 / 8) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros F lo sp a W H N1 N2 N3. unfold gz_fkl_okA in H.
    induction H as [| [l h] W' OK _ IH]; [exact I|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [| exact IH].
    cbn [fst snd] in OK. destruct OK as [[O1 O2] | (c & F' & N' & HIn & O)].
    - intros Ha. apply N1. lia.
    - destruct HIn as [E | []]. injection E as <- <- <-.
      destruct O as [[O1 O2] | [O1 O2]]; intros Ha; [apply N2 | apply N3]; lia.
  Qed.

   
  Lemma gzprintf_fk_popA : gzprintf_fk_popA_stmt.
  Proof.
    intros L RNG RNG' m m0 m1 m2 m3 m4 st st' d d' LB LBL LBL' FK ra sp sq tp fc fc' lo B F Xk X W0 W1 W2
      Hpre HQ1 HQ2 HQ16 HD0 MU0 WM0 WF0 MI0 ST0 AGs FKK MAPs SZs MIs F0 F64 ABLK FB1 FB2 AHs MU1 WM1 FK1 FKL1 MI2 ST2
      HPOST AGr MAPr FLG MU2 WM2 FK2 MI4 ST4 XS XSH.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct HPOST as ((FPK & MI3 & STK3 & RX3 & AH3 & LR3 & AP3 & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    assert (P9' : ATOP + 4096 <= lo) by exact P9.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK in *.
    set (q := bv_unsigned sq) in *. set (spz := bv_unsigned sp) in *.
    set (GD := GZV_D) in *.
    assert (HMX : GZPRINTF_D = GzWriteDSAU.GZPRINTF_FRAME_AU + 16 + Z.max 4096 GD) by reflexivity.
    pose proof (Z.le_max_l 4096 GD) as MXL. pose proof (Z.le_max_r 4096 GD) as MXR.
    set (MX := Z.max 4096 GD) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    assert (PGQ : ATOP + GzCallAU.GZA_PAGE <= q) by (unfold GzCallAU.GZA_PAGE; lia).
    assert (BLW : forall b, In b (blocksA LB LBL FK) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (A_BELOW _ _ _ _ _ _ P1 Hb)))).
     
    pose proof (GzDpostSeqAU.wfx_wr_okA _ lo q spz (fun _ => False) W0 ltac:(lia) WF0) as WO0.
    pose proof (W_AHEAP L RNG _ _ m m0 lo spz W0 P1 P9 S47 MU0 WM0 WO0) as AH0.
    assert (AP0 : apresS (blocksA LB LBL FK) spz (fun a => X a \/ xsysA tp a) m m0).
    { apply (A_WR _ q spz _ W0 m m0); [lia | exact BLW | exact MU0 | exact WM0 |].
      apply (GzDpostSeqAU.wfx_apres_okA (blocksA LB LBL FK) q spz (fun _ => False) (fun a => X a \/ xsysA tp a) W0);
        [intros a [] | exact WF0]. }
    destruct (W_STKSH L RNG _ _ m m0 lo spz W0 GZPRINTF_D P13 P14 P1 P9 S47 ltac:(lia) MU0 WM0 WO0) as [K0a K0b].
    

    set (Ws := [(al_fake L, al_fake L + FAKESZ); (shadow_of (al_fake L), shadow_of (al_fake L) + FAKESZ / 8);
                (q - 4096, q)]).
    pose proof (shok_of_stkA m0 spz GZPRINTF_D (spz - GZPRINTF_D) GZPRINTF_D eq_refl eq_refl K0a K0b) as SK0.
    pose proof (GzDpostSeqAU.shok_sub psegsAUS m0 (spz - GZPRINTF_D) GZPRINTF_D (q - 4096) 4096 SK0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [ZZ _].
    assert (MUs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch Ws m0 m1).
    { apply sm_munchA;
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.SM_STK; lia | exact AGs | exact ZZ | exact SZs]. }
    pose proof (wmono_of_mappedA m0 m1 MAPs) as WMs.
    assert (OKs : gz_fk_okA L lo spz Ws).
    { unfold gz_fk_okA, Ws.
      apply Forall_cons; [right; left; cbn [fst snd]; lia |].
      apply Forall_cons; [right; right; cbn [fst snd]; lia |].
      apply Forall_cons; [left; cbn [fst snd]; lia | apply Forall_nil]. }
    assert (FK1L : gz_fk_okA L lo spz W1)
      by (unfold gz_fk_okA in FK1 |- *; eapply Forall_impl; [| exact FK1]; cbn; intros iv Hiv; lia).
    destruct (FK_STKSH L RNG _ _ m0 m1 lo spz Ws GZPRINTF_D K0a K0b AH0 P9 S47 ltac:(lia) MUs WMs OKs) as [K1a K1b].
    destruct (FK_STKSH L RNG _ _ m1 m2 lo spz W1 GZPRINTF_D K1a K1b AHs P9 S47 ltac:(lia) MU1 WM1 FK1L) as [K2a K2b].
    assert (AP02 : apresS (blocksA LB LBL FK) spz (fun a => X a \/ xsysA tp a) m0 m2).
    { apply (A_FK L RNG (psa_m st) (blocksA LB LBL FK) lo spz _ m0 m2 (Ws ++ W1) AH0 P9 ltac:(lia) S47).
      - exact (munch_appA Ws W1 m0 m1 m2 MUs MU1).
      - intros x Hx. apply WM1. apply WMs. exact Hx.
      - apply Forall_app. split; [exact OKs | exact FK1L].
      - intros a Ha HK.
        destruct (fk_keep_outA L RNG (psa_m st) (blocksA LB LBL FK) m1 F a AHs F64 ABLK HK) as (O1 & O2 & O3).
        assert (OUT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W1 (bv_unsigned (Z_to_bv 64 a))).
        { change (Z_to_bv 64 a) with (Mem.wa a). rewrite Mem.wa_unsigned by exact Ha.
          apply (outside_fkl1A F q spz a W1 FKL1); [lia | exact O2 | exact O3]. }
        rewrite (MU1 _ OUT). exact (FKK a Ha HK). }
    

    assert (AP23 : apresS (blocksA LB LBL FK) spz (fun a => X a \/ xsysA tp a) m2 m3).
    { apply (A_SHIFT (blocksA LB LBL FK) lo q spz (fun a => Xk a \/ xsysA tp a) (fun a => X a \/ xsysA tp a) m2 m3);
        [lia | lia | exact BLW | |].
      - apply (A_LIST (blocksA LB LBL (FK ++ [FKBo 0 F])) (blocksA LB LBL FK) q _ m2 m3 AP3).
        intros b Hb. left. unfold GzCallAU.gz_blocksA in Hb |- *. apply in_app_or in Hb. apply in_or_app.
        destruct Hb as [Hb | Hb]; [left; exact Hb | right; apply in_or_app; left; exact Hb].
      - intros a [Ha | Ha]; [destruct (XS a Ha) as [H | H]; [left; left; exact H | right; exact H] | left; right; exact Ha]. }
    assert (SK2 : GzDpostSeqAU.shok psegsAUS m2 (spz - GZPRINTF_D) GZPRINTF_D)
      by exact (shok_of_stkA m2 spz GZPRINTF_D _ _ eq_refl eq_refl K2a K2b).
    assert (SK3 : GzDpostSeqAU.shok psegsAUS m3 (spz - GZPRINTF_D) GZPRINTF_D).
    { apply (GzDpostSeqAU.shok_agree psegsAUS m2 m3 (spz - GZPRINTF_D) GZPRINTF_D SK2). intros x Hx.
      destruct (GzDpostSeqAU.shrun_rep (spz - GZPRINTF_D) GZPRINTF_D x ltac:(lia) ltac:(lia) Hx) as (y & Hy & ->).
      apply (A_CLIENT _ q _ m2 m3 (shadow_of y) AP3 (GzDpostSeqAU.sh_addrA y ltac:(lia))).
      - apply A_CSTKSH; lia.
      - intros [HX | HX]; [exact (XSH y ltac:(lia) HX)|].
        rewrite X1 in HX. apply (A_XSYS _ y HX); [lia | reflexivity]. }
    destruct (stk_of_shokA m3 _ _ spz GZPRINTF_D eq_refl eq_refl SK3) as [K3a K3b].
    assert (FK2L : gz_fk_okA L lo spz W2)
      by (unfold gz_fk_okA in FK2 |- *; eapply Forall_impl; [| exact FK2]; cbn; intros iv Hiv; lia).
    destruct (FK_STKSH L RNG' _ _ m3 m4 lo spz W2 GZPRINTF_D K3a K3b AH3 P9 S47 ltac:(lia) MU2 WM2 FK2L) as [K4a K4b].
    

    set (LBs3 := blocksA LB LBL' FK).
    assert (AH3F : AHEAPS L RNG' (psa_m st') (FKBo 0 F :: LBs3) m3).
    { apply (H_APERM _ _ _ (blocksA LB LBL' (FK ++ [FKBo 0 F]))); [| exact AH3].
      unfold LBs3, GzCallAU.gz_blocksA. rewrite app_assoc.
      apply Permutation.Permutation_sym. apply Permutation.Permutation_cons_append. }
    destruct (H_FFLAG L RNG' (psa_m st') (FKBo 0 F :: LBs3) m3 0 F _ AH3F (or_introl eq_refl))
      as (_ & _ & FLB & FLT & FLAP & FLR & FLF & FLE).
    set (fl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) in *.
    assert (Hfl : fl = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 0 F) by reflexivity. clearbody fl.
    pose (m3' := fun x : word => if Z.eqb (bv_unsigned x) fl then Some (Z_to_bv 8 0) else m3 x).
    assert (E3 : forall x, bv_unsigned x <> fl -> m3' x = m3 x).
    { intros x Hx. unfold m3'. cbv beta. rewrite (proj2 (Z.eqb_neq _ _) Hx). reflexivity. }
    assert (FL64 : 0 <= fl < 2 ^ 64) by (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FLB); lia).
    assert (E3f : m3' (Z_to_bv 64 fl) = Some (Z_to_bv 8 0)).
    { unfold m3'. cbv beta. change (Z_to_bv 64 fl) with (Mem.wa fl). rewrite Mem.wa_unsigned by exact FL64.
      rewrite Z.eqb_refl. reflexivity. }
    assert (M33 : forall x, m3 x <> None -> m3' x <> None).
    { intros x Hx. destruct (Z.eq_dec (bv_unsigned x) fl) as [Ex | Ex].
      - unfold m3'. cbv beta. rewrite Ex, Z.eqb_refl. discriminate.
      - rewrite (E3 x Ex). exact Hx. }
    pose proof (@ATOP_range rc) as [_ AR2].
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (AP33 : apresS LBs3 spz (fun a => X a \/ xsysA tp a) m3 m3').
    { apply (A_LIST (FKBo 0 F :: LBs3) LBs3 spz _ m3 m3'); [| intros b Hb; left; right; exact Hb].
      apply (A_FK L RNG' (psa_m st') (FKBo 0 F :: LBs3) lo spz _ m3 m3' [(fl, fl + 1)] AH3F P9 ltac:(lia) S47).
      - intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx. destruct Hx as [Hx _]. apply E3. lia.
      - apply wmono_of_mappedA. exact M33.
      - apply Forall_cons; [right; left; cbn [fst snd] | apply Forall_nil].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ. lia.
      - intros a Ha HK. apply E3. change (Z_to_bv 64 a) with (Mem.wa a). rewrite Mem.wa_unsigned by exact Ha.
        destruct HK as [(b & Hb & Hab) | (a' & (cl & A & n & Hb & Ha') & ->)].
        + destruct (FLAP b Hb); lia.
        + destruct (A_BELOW _ _ _ _ _ _ AH3F Hb) as (B1 & B2 & B3). cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in B1, B2, B3.
          intros Ef. apply (shadow_off_ablkA fl (fl + 1) a' FLB); lia. }
    assert (AH3' : AHEAPS L RNG' (psa_m st') LBs3 m3').
    { apply (H_FREL L RNG' (psa_m st') LBs3 m3 m3' 0 F AH3F).
      - intros x Hx. apply E3. intros Ex. apply Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
        right; right; left. lia.
      - exact M33.
      - rewrite <- Hfl. exact E3f. }
    set (W34 := [(F, F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0); (shadow_of F, shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 / 8); (fl, fl + 1)]).
    assert (MU34 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W34 m3' m4).
    { intros x Hx. unfold W34 in Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
      assert (Nx : bv_unsigned x <> fl) by lia.
      rewrite (E3 x Nx). apply AGr. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. lia. }
    assert (AP34 : apresS LBs3 spz (fun a => X a \/ xsysA tp a) m3' m4).
    { apply (A_FK L RNG' (psa_m st') LBs3 lo spz _ m3' m4 W34 AH3' P9 ltac:(lia) S47).
      - exact MU34.
      - apply wmono_of_mappedA. intros x Hx. destruct (Z.eq_dec (bv_unsigned x) fl) as [Ex | Ex].
        + assert (Ex' : x = Z_to_bv 64 fl) by (rewrite <- Ex; symmetry; apply Z_to_bv_bv_unsigned).
          rewrite Ex', FLG. discriminate.
        + apply MAPr. rewrite <- (E3 x Ex). exact Hx.
      - assert (SA : shadow_of (al_fake L) <= shadow_of F) by (apply shadow_of_monoA; exact FB1).
        assert (SB : shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0 / 8 <= shadow_of (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0))
          by (apply shadow_of_addA; rewrite fsize0A; lia).
        assert (SC : shadow_of (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 0) <= shadow_of (al_fake L + FAKESZ))
          by (apply shadow_of_monoA; exact FB2).
        assert (SD : shadow_of (al_fake L + FAKESZ) = shadow_of (al_fake L) + FAKESZ / 8).
        { replace (al_fake L + FAKESZ) with (al_fake L + 8 * (FAKESZ / 8))
            by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; reflexivity).
          apply shadow_of_add8A. }
        unfold W34.
        apply Forall_cons; [right; left; cbn [fst snd]; lia |].
        apply Forall_cons; [right; right; cbn [fst snd]; lia |].
        apply Forall_cons; [right; left; cbn [fst snd] | apply Forall_nil].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ. lia.
      - intros a Ha HK.
        assert (W3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W34 a).
        { destruct (fk_keep_outA L RNG' (psa_m st') LBs3 m3 F a AH3F F64 ABLK HK) as (_ & O2 & O3).
          unfold W34. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact O2|]. split; [exact O3|]. split; [| exact I].
          destruct HK as [(b & Hb & Hab) | (a' & (cl & A & n & Hb & Ha') & ->)].
          - destruct (FLAP b (or_intror Hb)); lia.
          - destruct (A_BELOW _ _ _ _ _ _ AH3F (or_intror Hb)) as (B1 & B2 & B3).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in B1, B2, B3.
            apply (shadow_off_ablkA fl (fl + 1) a' FLB); lia. }
        change (Z_to_bv 64 a) with (Mem.wa a). apply MU34. rewrite Mem.wa_unsigned by exact Ha. exact W3. }
    assert (AP34' : apresS (blocksA LB LBL FK) spz (fun a => X a \/ xsysA tp a) m3 m4).
    { apply (A_LIST LBs3 (blocksA LB LBL FK) spz _ m3 m4); [exact (A_TRANS _ _ _ m3 m3' m4 AP33 AP34)|].
      intros b Hb. unfold GzCallAU.gz_blocksA in Hb. unfold LBs3, GzCallAU.gz_blocksA.
      apply in_app_or in Hb. destruct Hb as [Hb | Hb].
      - apply in_map_iff in Hb. destruct Hb as (k & <- & Hk). apply in_app_or in Hk. destruct Hk as [Hk | Hk].
        + left. apply in_or_app. left. apply in_map. apply in_or_app. left. exact Hk.
        + destruct (KP3 k Hk) as [Hk' | Hk'].
          * left. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk'.
          * right. exists k. split; [reflexivity|]. intros a Ha. left.
            destruct (XS a (Hk' a Ha)) as [HX | HX]; [exact HX | exfalso].
            assert (INB : In (GzCallAU.to_ablockS k) (blocksA LB LBL FK))
              by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
            specialize (BLW _ INB). unfold GzCallAU.to_ablockS in BLW. cbn in BLW.
            unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. lia.
      - left. apply in_or_app. right. exact Hb. }
    assert (AH4 : AHEAPS L RNG' (psa_m st') LBs3 m4).
    { apply (H_FREL L RNG' (psa_m st') LBs3 m3 m4 0 F AH3F); [rewrite <- Hfl; exact AGr | exact MAPr |].
      rewrite <- Hfl. exact FLG. }
     
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact FPK|]. split; [exact MI4|].
    split.
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_merge psegsAUS m4 lo q spz); [| exact ST4 | lia].
      exact (stk_monoA m3 m4 lo q MAPr STK3). }
    split; [exact (FK_RAUXV L RNG' _ _ m3 m4 q spz W2 B RX3 AH3 PGQ S47 ltac:(lia) MU2 WM2 FK2)|].
    split; [exact AH4|].
    split; [exact LR3|].
    split.
    { apply (A_TRANS _ _ _ m m0 m4); [exact AP0|].
      apply (A_TRANS _ _ _ m0 m2 m4); [exact AP02|].
      apply (A_TRANS _ _ _ m2 m3 m4); [exact AP23 | exact AP34']. }
    split; [exact (FK_SYS L RNG' _ _ m3 m4 q spz W2 _ SC3 AH3 PGQ S47 MU2 WM2 FK2)|].
    split; [exact (FK_ERRNO L RNG' _ _ m3 m4 q spz W2 tp _ EC3 AH3 PGQ S47 X1 MU2 WM2 FK2)|].
    split; [exact (FK_SCHED L RNG' _ _ m3 m4 q spz W2 d' SR3 AH3 PGQ S47 MU2 WM2 FK2)|].
    split.
    { intros k Hk. destruct (KP3 k Hk) as [H | H]; [left; exact H | right]. intros a Ha.
      destruct (XS a (H a Ha)) as [HX | HX]; [exact HX|]. exfalso.
      assert (INB : In (GzCallAU.to_ablockS k) (blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
      specialize (BLW _ INB). unfold GzCallAU.to_ablockS in BLW. cbn in BLW.
      unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. lia. }
    split; [exact (FK_RT L RNG' _ _ m3 m4 q spz W2 RT3 AH3 PGQ S47 MU2 WM2 FK2)|].
    split; [exact (FK_GLOB L RNG' _ _ m3 m4 q spz W2 GL3 AH3 PGQ S47 MU2 WM2 FK2)|].
    exact (conj K4a K4b).
  Qed.

End GzPrintfFkAU.
