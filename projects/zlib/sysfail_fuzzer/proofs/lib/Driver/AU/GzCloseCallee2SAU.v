(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzOpenSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseCalleeSAU.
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

Section GzCloseCallee2SAU.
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
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variables (IEND_DEPTH_SAU GZERRN_DEPTH_SAU DEND_DEPTH_SAU : Z).

   
  #[local] Notation cpreA := (GzCloseCalleeSAU.cpreA (rc:=rc) AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
                                rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation ids_listedA := GzCloseCalleeSAU.ids_listedA.
  #[local] Notation callee_postA := (GzCloseCalleeSAU.callee_postA (rc:=rc) AHEAPS apresS sched_rep sched_fp rauxv_okA
                                       sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS).
   
  #[local] Abbreviation bmapD d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
   
   
   
  Definition iend_gz_spec_zSAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (pv : Z) (z : ZIface.zstrm) (s : InflateState.inflate_state)
           (lo B : Z),
      bv_unsigned a0 = pv ->
      gz_infrep m (bmapD d LBL) pv z s -> Inflate.inflateStateCheck s = false ->
      ids_listedA d LBL (gz_inf_blks s) ->
      (exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= pv /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k
                 /\ forall b, In b (gz_inf_blks s) -> bmapD d LBL b <> Some k) ->
      cpreA IEND_DEPTH_SAU 0 L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) d) st
        (callee_postA IEND_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (fun a => GzStateBlkA.gz_blks_fpA (bmapD d LBL) (gz_inf_blks s) a \/ (pv + 56 <= a < pv + 64))
           (gz_inf_blks s) (fun _ => True))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_inflateEnd) fc None m (seg_rom psegsAUS)).

   
   
   
  Definition msg_freesA (g : gzst) : list N := match gz_msg_freed g with Some b => [b] | None => [] end.

  Definition gz_error_null_spec_zSAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p ma : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsAUS m (p + 120) [GzStateP.c4 (gz_err g)] ->
      - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      rw_cells psegsAUS m (p + 128) [GzStateP.c8 ma] ->
      GzStateAU.msg_okA m (bmapD d LBL) g ma ->
       
      (exists kS : ablk3, In kS LBL /\ LibBlkMapA.ab3_addr kS = p /\ 248 <= LibBlkMapA.ab3_size kS) ->
      GzHandleSAU.gz_blkA m p ->
      (forall (b : N) (s : list Z) (k : ablk3), gz_msg g = GzMsg b s -> bmapD d LBL b = Some k ->
         LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k) ->
      ids_listedA d LBL (msg_freesA g) ->
      cpreA GZERRN_DEPTH_SAU GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (callee_postA GZERRN_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (GzOpenSAU.gz_error_xA (bmapD d LBL) p g) (msg_freesA g)
           (fun m' => rw_cells psegsAUS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAUS m' (p + 128) [GzStateP.c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).

   
  Definition gz_error_null_at_zSAU_stmt (T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p ma : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsAUS m (p + 120) [GzStateP.c4 (gz_err g)] ->
      - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      rw_cells psegsAUS m (p + 128) [GzStateP.c8 ma] ->
      GzStateAU.msg_okA m (bmapD d LBL) g ma ->
       
      (exists kS : ablk3, In kS LBL /\ LibBlkMapA.ab3_addr kS = p /\ 248 <= LibBlkMapA.ab3_size kS) ->
      GzHandleSAU.gz_blkA m p ->
      (forall (b : N) (s : list Z) (k : ablk3), gz_msg g = GzMsg b s -> bmapD d LBL b = Some k ->
         LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k) ->
      ids_listedA d LBL (msg_freesA g) ->
      cpreA GZERRN_DEPTH_SAU T L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (callee_postA GZERRN_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (GzOpenSAU.gz_error_xA (bmapD d LBL) p g) (msg_freesA g)
           (fun m' => rw_cells psegsAUS m' (p + 120) [GzStateP.c4 0] /\ rw_cells psegsAUS m' (p + 128) [GzStateP.c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).

  Lemma gz_error_null_spec_at_zSAU :
    gz_error_null_spec_zSAU_stmt <-> gz_error_null_at_zSAU_stmt GzOpenS.GZERROR_TICKS.
  Proof. split; intro H; exact H. Qed.

   
   
   
  Definition dend_gz_spec_zSAU_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (pv : Z) (z : ZIface.zstrm) (s : DeflateState.deflate_state)
           (lo B : Z),
      bv_unsigned a0 = pv ->
      gz_defrep m (bmapD d LBL) pv z s -> Deflate.deflateStateCheck s = false ->
      ids_listedA d LBL (gz_def_blks s) ->
      (exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= pv /\ pv + 112 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k
                 /\ forall b, In b (gz_def_blks s) -> bmapD d LBL b <> Some k) ->
      cpreA DEND_DEPTH_SAU 0 L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG
        (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzDef z s)) d) st
        (callee_postA DEND_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG LB LBL FK lo B m d
           (fun a => GzStateBlkA.gz_blks_fpA (bmapD d LBL) (gz_def_blks s) a \/ (pv + 56 <= a < pv + 64))
           (gz_def_blks s) (fun _ => True))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_deflateEnd) fc None m (seg_rom psegsAUS)).

End GzCloseCallee2SAU.
