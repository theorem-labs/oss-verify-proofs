(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzOpenSA GzHandleSA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Exec InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSk64WalkLibA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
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

Section GzSk64ErrInlineSA.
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

  #[local] Abbreviation cpreA :=
    (GzCloseCalleeSA.cpreA AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (GzCloseCalleeSA.cpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation bmapD d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

  

  Definition gzsk_err_cutA (RNG : footprint) (m : mem) (lo p : Z) (g : gzst) (ma : Z)
      (sp s0 s4 s5 : word) : Prop :=
    exists (spe s0o s1o s2o s3o s4o s5o s6o s7o s8o rao : word)
           (pos pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    sp = Z_to_bv 64 (bv_unsigned spe + -80) /\ s0 = Z_to_bv 64 (p + 16) /\
    s4 = Z_to_bv 64 pos /\ s5 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) /\
    p + 248 <= 2 ^ 64 /\
    rw_cells psegsAS m p (GzSk64WalkLibA.sk64_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) /\
    mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned spe + -80) /\
    rw_cells psegsAS m (bv_unsigned spe + -80)
      [C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] /\
    lo + 80 <= bv_unsigned spe /\ ATOP <= lo /\ bv_unsigned spe <= 2 ^ 47 /\
    rng RNG lo (bv_unsigned spe - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\
    p mod 8 = 0 /\ u8ro psegsAS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) /\
    amem_rng p 248 /\ GzHandleSA.gz_fpA RNG p /\
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p).

  

  Definition gzsk_err_inline_postA (D : Z) (sp gp tp s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 a0 : word) (L : alayout)
      (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (m : mem) (d : DSA) (X : Z -> Prop)
      (F : list N) (R : mem -> Prop) {A : Type} : (A * DSA) -> PStateA -> footprint -> machine_state -> Prop :=
    fun res st' RNG' ms' => let '(_, d') := res in
      exists (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2' s8' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list ablk3),
      ms' = MS (mkR ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8' s9 s10 s11 t3 t4 t5 t6)
               F' (Z_to_bv 64 (AddrAS.f_gzseek64 + 616)) fc' None m' (seg_rom psegsAS)
      /\ cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'
      /\ GzCloseCalleeSA.freed_postA d d' LBL LBL' F
      /\ R m'.

  

  Definition gzsk_err_inlineA_stmt (D T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p ma : Z) (g : gzst) (lo B : Z),
      a0 = Z_to_bv 64 p -> 0 < p -> s7 = Z_to_bv 64 p ->
      s1 = Z_to_bv 64 (p + 120) -> s3 = Z_to_bv 64 SHB -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 15) ->
      (gz_err g = 0 \/ gz_err g = -5) ->
      rw_cells psegsAS m (p + 120) [GzStateP.c4 (gz_err g)] ->
      rw_cells psegsAS m (p + 128) [GzStateP.c8 ma] ->
      GzStateA.msg_okA m (bmapD d LBL) g ma ->
       
      (exists kS : ablk3, In kS LBL /\ LibBlkMapA.ab3_addr kS = p /\ 248 <= LibBlkMapA.ab3_size kS) ->
      GzHandleSA.gz_blkA m p ->
      (forall (b : N) (s : list Z) (k : ablk3), gz_msg g = GzMsg b s -> bmapD d LBL b = Some k ->
         LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k) ->
      GzCloseCalleeSA.ids_listedA d LBL (GzCloseCalleeSA.msg_freesA g) ->
      gzsk_err_cutA RNG m lo p g ma sp s0 s4 s5 ->
      cpreA D T L RNG m st d LB LBL FK (Z_to_bv 64 (AddrAS.f_gzseek64 + 588)) sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (gzsk_err_inline_postA D sp gp tp s0 s1 s3 s4 s5 s6 s7 s9 s10 s11 a0 L RNG LB LBL FK lo B m d
           (GzOpenSA.gz_error_xA (bmapD d LBL) p g) (GzCloseCalleeSA.msg_freesA g)
           (fun m' => rw_cells psegsAS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAS m' (p + 128) [GzStateP.c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrAS.f_gzseek64 + 532)) fc None m (seg_rom psegsAS)).
End GzSk64ErrInlineSA.
