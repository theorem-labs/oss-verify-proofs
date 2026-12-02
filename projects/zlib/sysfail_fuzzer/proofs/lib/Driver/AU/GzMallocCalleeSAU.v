(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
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

Section GzMallocCalleeSAU.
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
   
  Variable GZMALLOC_DEPTH_SAU : Z.

   
  Definition cpreA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
      errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B.
  Definition cpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
      (B : Z) (RNG' : footprint) : Prop :=
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

   
  Definition malloc_tA (d : DSA) (e : Z) : DslZlibS.zt :=
    DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) (DslZlibS.zt_sys (DState.d_t d))) e.

   
  Definition malloc_resA (n : Z) (d : DSA) (LBL : list ablk3) (r : option (Prog.blk * (Z -> Z))) (a : Z) (d' : DSA)
      (LBL' : list ablk3) (m' : mem) : Prop :=
    match r with
    | None =>
        a = 0 /\ LBL' = LBL
        /\ d' = DState.sd_alloc_n (DState.sd_t d (malloc_tA d DslZlibS.ENOMEM))
                  (DslBytes.m32 (DState.d_alloc_n d + 1))
    | Some (b, f) =>
        b = Z.to_N (DState.d_alloc_n d) /\ f = ZHooksD.G0 (DState.d_alloc_n d)
        /\ 0 < a /\ a mod 8 = 0
        /\ exists (k : ablk3) (junk : list byte),
             LBL' = k :: LBL /\ LibBlkMapA.ab3_addr k = a /\ LibBlkMapA.ab3_size k = n
             /\ d' = DState.sd_alloc_n
                       (DState.sd_t (DState.sd_blocks d ((b, (fst (fst k), n)) :: DState.d_blocks d))
                          (malloc_tA d (DslZlibS.zt_errno (DState.d_t d))))
                       (DslBytes.m32 (DState.d_alloc_n d + 1))
             /\ rw_cells psegsAUS m' a [CB (Z.to_nat n) junk]
              
             /\ GzStateAU.blk_shA m' a n
    end.

   
   
   
  Definition malloc_spec_sAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (n lo B : Z),
      bv_unsigned a0 = n ->
      1 <= n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
       
      (exists tr : list Z,
         AMalloc_iface.aunw m L RNG lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC sp s0 ra tr) ->
      bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC ->
      cpreA GZMALLOC_DEPTH_SAU 1 L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk n) d) st
        (fun res st' RNG' ms' => let '(r, d') := res in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (LBL' : list ablk3)
                  (a : Z),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 a) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                           s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc None m' (seg_rom psegsAUS)
             /\ cpostA GZMALLOC_DEPTH_SAU sp tp L RNG LB LBL FK (fun _ => False) lo m st' d' m' LBL' fc B RNG'
             /\ GzCallAU.gz_bkeepA d d' LBL (fun _ => False)    
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'                
             /\ malloc_resA n d LBL r a d' LBL' m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_tramp_malloc) fc None m (seg_rom psegsAUS)).
End GzMallocCalleeSAU.
