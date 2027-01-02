(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Api14.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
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
Local Notation wz z := (Z_to_bv 64 z).
 
#[local] Abbreviation def_blksS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks.

 
Definition GZ_DEFLATEINIT2_TICKS_AU : Z := 5.



Definition gzdi_winAU (pv : Z) (a : Z) : Prop := pv + 16 <= a < pv + 24 \/ pv + 40 <= a < pv + 112.

Section GzDeflInitCallSAU.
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
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
   
  Variable GZ_DEFLATEINIT2_STACK_SAU : Z.
   
  Local Notation dcfg_okS := DeflPremA.dcfg_okA.

   
  Definition cpreA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
      errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.
  Definition cpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
      (B : Z) (RNG' : footprint) : Prop :=
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

  

  Definition gzdi_resAU (pv : Z) (d d' : DSA) (LBL LBL' : list ablk3) (m' : mem) (os : option deflate_state)
      (zr : ZRet) : Prop :=
    match os with
    | Some ds =>
        zr_rc zr = Z_OK
        /\ gz_defrep m' (LibBlkMapA.bmapA (DState.d_blocks d') LBL') pv (zr_strm zr) ds
        /\ ds_gzhead ds = 0
        /\ (forall b, In b (def_blksS ds) ->
              DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d'
              /\ exists k, LibBlkMapA.bmapA (DState.d_blocks d') LBL' b = Some k /\ In k LBL')
        

        /\ (exists (BN : list (N * (aptrA * Z))) (LN : list ablk3),
              DState.d_blocks d' = BN ++ DState.d_blocks d /\ LBL' = LN ++ LBL
              /\ LibBlkMapA.lbl_relA BN LN /\ map fst BN = rev (def_blksS ds))
        /\ exists j1 j2 : list byte,
             rw_cells psegsAUS m' (pv + 16) [CB 8 j1] /\ rw_cells psegsAUS m' (pv + 40) [CB 72 j2]
    | None =>
        zr_rc zr <> Z_OK /\ LBL' = LBL
        /\ exists j1 j2 : list byte,
             rw_cells psegsAUS m' (pv + 16) [CB 8 j1] /\ rw_cells psegsAUS m' (pv + 40) [CB 72 j2]
    end.

   
   
   
  Definition gz_deflateInit2_stmtSAU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (pv level strategy ver lo B : Z) (junk0 junk1 : list byte),
       
      rw_cells psegsAUS m pv [CB 64 junk0; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv ->
      (exists k, In k (LB ++ LBL) /\ LibBlkMapA.ab3_addr k <= pv
                 /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
       
      AddrAUS.img_lo <= ver -> ver < AddrAUS.img_hi ->
      bytes_at psegsAUS m ver (Stdio.to_bytes [49]) -> shz psegsAUS m ver 1 ->
       
      dcfg_okS m ->
      cpreA GZ_DEFLATEINIT2_STACK_SAU GZ_DEFLATEINIT2_TICKS_AU L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
           (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) (mkZCall [] 0 zstrm0) level 8 31 8 strategy) d) st
        (fun res st' RNG' ms' => let '(r, d') := res in let '(os, zr) := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem)
                  (LBL' : list ablk3),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegsAUS)
             /\ -2^31 <= zr_rc zr < 2^31
             /\ cpostA GZ_DEFLATEINIT2_STACK_SAU sp tp L RNG LB LBL FK (gzdi_winAU pv) lo m st' d' m' LBL' fc' B RNG'
             /\ GzCallAU.gz_bkeepA d d' LBL (fun _ => False)    
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'                
             /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + GZ_DEFLATEINIT2_TICKS_AU
             /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d    
             /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->    
                   ZHooksD.blk_lookup x (DState.d_blocks d') = Some e)
             /\ dcfg_okS m'
             /\ gzdi_resAU pv d d' LBL LBL' m' os zr)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz level) (wz 8) (wz 31) (wz 8) (wz strategy) (wz ver) (wz 112)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrAUS.f_deflateInit2_) fc None m (seg_rom psegsAUS)).
End GzDeflInitCallSAU.
