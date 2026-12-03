(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzOpenSA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseCalleeSA.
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

Section GzCloseCalleeAtSA.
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
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables (FREE_DEPTH_SA IEND_DEPTH_SA GZERRN_DEPTH_SA : Z).

   
  #[local] Notation cpreA := (GzCloseCalleeSA.cpreA (rc:=rc) AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA
    RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation callee_postA := (GzCloseCalleeSA.callee_postA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA
    sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Notation msg_freesA := GzCloseCalleeSA.msg_freesA.
  #[local] Notation ids_listedA := GzCloseCalleeSA.ids_listedA.

   
  #[local] Abbreviation bmapD d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

   
   
   
  Definition gz_error_null_spec_zSA_stmt_at (T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p ma : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsAS m (p + 120) [GzStateP.c4 (gz_err g)] ->
      - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      rw_cells psegsAS m (p + 128) [GzStateP.c8 ma] ->
      GzStateA.msg_okA m (bmapD d LBL) g ma ->
       
      (exists kS : ablk3, In kS LBL /\ LibBlkMapA.ab3_addr kS = p /\ 248 <= LibBlkMapA.ab3_size kS) ->
      GzHandleSA.gz_blkA m p ->
      (forall (b : N) (s : list Z) (k : ablk3), gz_msg g = GzMsg b s -> bmapD d LBL b = Some k ->
         LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k) ->
      ids_listedA d LBL (msg_freesA g) ->
      cpreA GZERRN_DEPTH_SA T L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (callee_postA GZERRN_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (GzOpenSA.gz_error_xA (bmapD d LBL) p g) (msg_freesA g)
           (fun m' => rw_cells psegsAS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAS m' (p + 128) [GzStateP.c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).

   
  Lemma gz_error_null_at_placed :
    gz_error_null_spec_zSA_stmt_at GzOpenS.GZERROR_TICKS =
    @GzCloseCalleeSA.gz_error_null_spec_zSA_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
      sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV GZERRN_DEPTH_SA.
  Proof. reflexivity. Qed.
End GzCloseCalleeAtSA.
