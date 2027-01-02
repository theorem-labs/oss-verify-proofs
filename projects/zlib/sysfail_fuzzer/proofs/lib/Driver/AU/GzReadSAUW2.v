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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzReadSAU GzReadSAUW.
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

Section GzReadSAUW2.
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
   
  Variables GZDECOMP_DEPTH_SAU GZREAD_DEPTH_SAU GZREADX_DEPTH_SAU : Z.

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
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation hpostA := (GzReadSAU.rd_hpostA gz_defrep gz_infrep).
  #[local] Abbreviation buf_preA := (GzReadSAU.buf_preA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation buf_bytesA := GzReadSAU.buf_bytesA.
  #[local] Abbreviation rep_hnA := (GzReadSAU.rep_hnA gz_defrep gz_infrep).
  #[local] Abbreviation hpostWA := (GzReadSAUW.rd_hpostWA gz_defrep gz_infrep).

   
  Definition rdo_contractBKA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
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
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
   
  Definition rd_contractBKA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBKA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ L m' L' => Q res L m' L').

   
  Definition blk_mkeepA (g g' : gzst) (L L' : N -> option ablk3) : Prop :=
    forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g') -> L' b0 = L b0.

  

  Definition rd_f2A (g : gzst) (d : DSA) : Prop :=
    SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
    SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX.
  

  Definition rd_f2sA (g : gzst) (d : DSA) : Prop := rd_f2A g d /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
    /\ - 2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31.

   
  Definition rdo_contractBKDA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DSA -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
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
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
   
  Definition rd_contractBKDA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DSA -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop)
      (W : Z -> Prop) (Q : A -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBKDA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W (fun res _ L m' L' => Q res L m' L').

  

  Definition rdo_contractBKDHA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DSA -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop) (gres : A -> gzst) (dpost : A -> DSA -> Prop)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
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
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'
             /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') (gres res) (LB ++ LBL')
             /\ dpost res d'
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
   
  Definition rd_contractBKDHA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DSA -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop)
      (W : Z -> Prop) (gres : A -> gzst) (dpost : A -> DSA -> Prop)
      (Q : A -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBKDHA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W gres dpost (fun res _ L m' L' => Q res L m' L').

  

  Definition rdo_contractBKDBA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop) (dpre : DSA -> Prop)
      (xpre : mem -> (N -> option ablk3) -> word -> Prop) (W : Z -> Prop) (gres : A -> gzst)
      (Q : A -> mem -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (st : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapA (DState.d_blocks d) LBL) tp ->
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
             /\ GzCallAU.gz_lkeepA d d' LBL LBL'
             /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') (gres res) LBL'
             /\ GzCallAU.gz_bkeepA d d' LBL (fun a => gzfpA (bmapA (DState.d_blocks d) LBL) p g a)
             /\ Q res m (bmapA (DState.d_blocks d) LBL) m' (bmapA (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsAUS)).
   
  Definition rd_contractBKDBA {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (dpre : DSA -> Prop) (xpre : mem -> (N -> option ablk3) -> word -> Prop)
      (W : Z -> Prop) (gres : A -> gzst) (Q : A -> (N -> option ablk3) -> mem -> (N -> option ablk3) -> Prop) : Prop :=
    rdo_contractBKDBA D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre dpre xpre W gres (fun res _ L m' L' => Q res L m' L').

  

  Definition rep_hnWA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (h nx : Z) : Prop :=
    exists m0, repA m0 L p (gz_set_have 0 g) /\ rw_cells psegsAUS m p [C4 (wz h)]
      /\ rw_cells psegsAUS m (p + 8) [C8 (wz nx)]
      /\ (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m x = m0 x).

   
  Definition rd_hpostW2A {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option ablk3) -> Prop :=
    fun res m' L' => hpostA gres p res m' L' /\ GzReadRun.gz_wq (gres res) /\ GzReadRun.gz_ui (gres res)
      /\ (GzStateS.gz_how (gres res) = GzStateS.COPY -> GzStateS.gz_avail_in (gres res) = 0).

  #[local] Abbreviation rdcBKDA := rd_contractBKDA.
  #[local] Abbreviation rdcBKDHA := rd_contractBKDHA.
  #[local] Abbreviation rdcBKDBA := rd_contractBKDBA.

  

  Definition GZDECOMP_TICKS_WAU : Z := 4.
  Lemma GZDECOMP_TICKS_WAU_ok : GzReadPW2.GZDECOMP_TICKS_W <= GZDECOMP_TICKS_WAU.
  Proof. unfold GZDECOMP_TICKS_WAU, GzReadPW2.GZDECOMP_TICKS_W. lia. Qed.

  Definition gz_decomp_user_stmtSAUW2K : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> 0 <= n <= GzReadM.GZ_RD_LEN_MAX ->
      forall f : nat, (GzReadM.GZ_RD_FUEL <= f)%nat ->
      rdcBKDHA GZDECOMP_DEPTH_SAU GZDECOMP_TICKS_WAU AddrAUS.f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g)
        (rd_f2sA g)
        (fun m L tp => 0 < b /\ errno_addrA tp mod 4 = 0
           /\ rw_cells psegsAUS m (p + 160) [C8 (GzReadP.wz b)] /\ rw_cells psegsAUS m (p + 168) [C4 (GzReadP.wz n)]
           /\ buf_preA p g b n m L tp
           /\ (forall a, b <= a < b + n -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
           /\ (forall a, GzReadP.in_buf b n a -> ~ GzCallAU.gz_locale_fpA LOCPS tp a)
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        (GzReadP.in_buf b n)
        (fun r => snd r) (fun r d' => rd_f2sA (snd r) d')
        (fun r L m' L' => let '(_, bytes, g') := r in
           rep_hnWA m' L' p g' (Z.of_nat (length bytes)) b
           /\ GzReadM.gz_rhinv (gz_set_have 0 g') /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytesA b bytes m'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ blk_mkeepA g g' L L'
           /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
           /\ (exists junk, rw_cells psegsAUS m' b [CB (Z.to_nat n) junk])).

  Definition gz_read_stmtSAUW2K : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDBA GZREAD_DEPTH_SAU GzReadPW2.GZREAD_TICKS_W AddrAUS.f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (rd_f2sA g)
        (fun m L tp => errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall a, GzReadP.in_buf b len a -> ~ GzCallAU.gz_locale_fpA LOCPS tp a)
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => rd_hpostW2A snd p r m' L' /\ buf_bytesA b (fst r) m' /\ blk_mkeepA g (snd r) L L'
           /\ (exists junk, rw_cells psegsAUS m' b [CB (Z.to_nat len) junk]) /\ Z.of_nat (length (fst r)) <= len).

  Definition gzread_stmtSAUW2K : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> 0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdcBKDBA GZREADX_DEPTH_SAU GzReadPW2.GZREADX_TICKS_W AddrAUS.f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f sf f len g)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => 0 < p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
           /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ GzBoundS.gz_bndU g
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))
        (rd_f2sA g)
        (fun m L tp => errno_addrA tp mod 4 = 0 /\ buf_preA p g b len m L tp
           /\ (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) /\ 0 < b
           /\ (forall a, GzReadP.in_buf b len a -> ~ GzCallAU.gz_locale_fpA LOCPS tp a)
           /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp)
        (GzReadP.in_buf b len) (fun r => snd r)
        (fun r L m' L' => let '(_, bytes, g') := r in
           rd_hpostW2A (fun _ => g') p r m' L' /\ buf_bytesA b bytes m' /\ blk_mkeepA g g' L L'
           /\ (exists junk, rw_cells psegsAUS m' b [CB (Z.to_nat len) junk])).
End GzReadSAUW2.
