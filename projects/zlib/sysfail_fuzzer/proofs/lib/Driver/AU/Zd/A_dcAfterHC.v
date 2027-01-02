(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitHookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdEndWalkU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcHookC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcBlit2A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcRun14A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcCtxC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcStageC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcAfterBC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ZA0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_cfg d))).
Local Notation FREES5 d n :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk4 n)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk4 n))
   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n))
   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 n)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 n))
   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 n)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 n)) ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.ZF (Z.to_N n)]).
Section After.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Hypothesis OKH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_ok.
  Hypothesis DEQ_DC14 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcRepA.DEQ_DC14_rowA.
  Hypothesis RDI_DC14 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcRepA.RDI_DC14_rowA.
  Hypothesis PH_DEQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcRepA.PH_DEQ_rowA.
  Hypothesis FHH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fH.
  Hypothesis FPH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fP.
  Hypothesis FWH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fW.
  Hypothesis FSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fS.
  Hypothesis FAILH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fail.
  Hypothesis FRETH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fret.
  Hypothesis HH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_h.
  Theorem after_hC : forall (L : alayout) (RNG0 RNG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (ps0 ps1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m1 : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ds dt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (S : Z)
      (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (gh : Z)
      (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj j0 j8 j56 j64 : list byte)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd : Z) (p0 : aptrA) (A0 : Z) (ow op : og) (bz kv : ablk3)
      (y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcCtxC.dc_ctxC AI RESV L RNG0 d ps0 LB LBL FK m HA z ds dt S p gh
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_src dt p S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 wsrc psrc hsrc bsrc lo sp pv pd bz kv fc ->
    BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.isnoneA op ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_fp RNG1 sp pv pd ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_sfp RNG1 S (A0 + 32) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.midC AI L RNG0 RNG1 ps0 ps1 LB LBL FK
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onlA op (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size dt * 2) ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onlA ow (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size dt * 2)
       ++ [(p0, A0, 32 + 1 * 5968)]) m m1 sp lo pd ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_EXT m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.adcA_frame sp m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (A0 + 32 + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (A0 + 32 + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A0 + 32 + 132))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A0 + 32 + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 pd [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 112 pdj] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 (A0 + 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_prv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_src dt p S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.ovalA ow)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.ovalA op))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitHookU.zev_of (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size dt) 2
                  :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitHookU.zev_of (BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize dt) 4
                  ::
                  (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.anyd (BITx d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d) then FREES5 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d) else [])))
             (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcRun14A.dc_res14 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0 (BITx d) ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d))))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onbA op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size dt * 2)
                       ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.onbA ow (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d)) (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size dt * 2)
                       ++ [(Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d), (p0, 32 + 1 * 5968))] ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)))
      ps1
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_copyCS.copy_postA AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A12_keepA.keep_def12A 5 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcStmt.A_DC_RA_H) (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) y5 y6 y7 (wz (A0 + 32)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (wz 0)
               (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_hash_size dt)) (wz 2) (wz ZA0) y14 y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (A0 + 32 + 96))) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64)))
               (wz (A0 + 32 + 112)) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80))) (wz (pv + 64))
               (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (A0 + 32 + 112))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros L RNG0 RNG1 d ps0 ps1 LB LBL FK m m1 HA z ds dt S p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      z0 z1 wsrc psrc hsrc bsrc pdj j0 j8 j56 j64 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 A0 ow op bz kv
      y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31
      CTX B0 B1 B2 SGEO FP SFP MID AEF1 WF1 PDJ1 NC1.
    pose proof CTX as ((AN0 & AN1 & IDS & LREL & SCH & CFGd) & (RV & HCI & U2 & U1 & TRS)
                       & (HP0 & DQ & SAt & R4 & LG & SY & RD) & (SRC & SIV & WSR & HSR & LBR)
                       & (GEO & LOA & LOH & LOS & SPT & FRM0 & FSTK & FIMG) & (IZ & Z1 & Z2) & (IKV & KV1 & KV2)).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (pd + 112 <= lo \/ sp <= pd)) in PDS.
    change (id (pd + 112 <= pv \/ pv + 112 <= pd)) in PVD.
    set (n := d_alloc_n d) in *.
    set (WS := ds_w_size dt) in *. set (HS := ds_hash_size dt) in *. set (LBS := ds_lit_bufsize dt) in *.
    set (NL1 := ZdInitLibA.onlA op (32 + WS * 2) ++ ZdInitLibA.onlA ow (32 + WS * 2) ++ [(p0, A0, 32 + 1 * 5968)]) in *.
    assert (INS : In (p0, A0, 32 + 1 * 5968) NL1)
      by (unfold NL1; repeat (apply in_or_app; right); left; reflexivity).
    set (src := dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) in *.
    set (c1 := dc_prv (dc_win src (ZdInitLibA.ovalA ow)) (ZdInitLibA.ovalA op)) in *.
    unfold A_dcStmt.adcA_frame in WF1.
    match type of WF1 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 192, FC); (pd, [CB 112 pdj]); (A0 + 32, dc_cells c1)]) end.
    assert (FCL : Forall (A_dcHookC.clC (NL1 ++ LB ++ LBL) sp m1) CL).
    { unfold CL.
      apply Forall_cons; [split; [exact WF1| right; cbn; lia]|].
      apply Forall_cons.
      { split; [exact PDJ1|]. left. exists bz.
        split; [apply in_or_app; right; apply in_or_app; left; exact IZ|].
        cbn [fst snd cells_size csize]. lia. }
      apply Forall_cons; [| apply Forall_nil].
      split; [exact NC1|]. left. exists (p0, A0, 32 + 1 * 5968).
      split; [apply in_or_app; left; exact INS|].
      cbn [fst snd]. rewrite A_dcKitA.dc_cells_sizeZA. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    set (D1 := sd_blocks d (ZdInitLibA.onbA op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 n) (32 + WS * 2) ++ ZdInitLibA.onbA ow (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 n) (32 + WS * 2)
                            ++ [(Z.to_N n, (p0, 32 + 1 * 5968))] ++ d_blocks d)).
    change (wz ZA0) with (wz A_hookStmt.A_FA_ZALLOC).
    eapply (A_dcHookC.hook_midC AI RESV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n) L RNG0 RNG1 D1 ps0 ps1 LB LBL FK NL1 m m1)
      with (CL := CL) (bz := bz).
    - exact MID.
    - exact RV.
    - exact HCI.
    - exact U2.
    - exact U1.
    - exact AEF1.
    - exact SCH.
    - rewrite TK3. lia.
    - exact CFGd.
    - lia.
    - lia.
    - unfold A_hookStmt.HOOK_HDR_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX. lia.
    - exact FSTK.
    - exact FIMG.
    - exact IZ.
    - exact Z1.
    - exact Z2.
    - exact PD8.
    - lia.
    - exact LOA.
    - exact LOS.
    - exact SPT.
    - exact SP16.
    - exact FCL.
    -
      intros ox ps2 RNG2 m2 u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 BOX LE12 MID2 OBX AEF2 FCL2.
      assert (BX : BITx d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n) = ZdInitLibA.isnoneA ox) by (rewrite BOX; reflexivity).
      unfold CL in FCL2.
      apply Forall_cons_iff in FCL2 as [(WF2 & _) FCa]. apply Forall_cons_iff in FCa as [(PDJ2 & _) FCa].
      apply Forall_cons_iff in FCa as [(NC2 & _) _].
      cbn [fst snd] in WF2, PDJ2, NC2.
      pose proof MID2 as (HP2 & _ & _ & MI2 & RT2 & ST2 & _).
      assert (INS2 : In (p0, A0, 32 + 1 * 5968) (ZdInitLibA.onlA ox (req_fa HS 2) ++ NL1))
        by (apply in_or_app; right; exact INS).
      destruct (A_dcStageC.stage_factsC AI RESV L RNG0 RNG1 RNG2 d ps0 ps2 LB LBL FK m m2 HA z ds dt S p gh src z0 z1
                  wsrc psrc hsrc bsrc lo sp pv pd bz kv fc _ p0 A0 CTX MID2 INS2 SGEO FP SFP LE12)
        as (FP2 & SFP2 & ZA2 & _ & OP2 & ZSV2 & ZNS2).
      assert (ED : sd_blocks D1 (ZdInitLibA.onbA ox (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n) (req_fa HS 2) ++ d_blocks D1)
                   = sd_blocks d (ZdInitLibA.onbA ox (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk3 n) (32 + HS * 2)
                                  ++ ZdInitLibA.onbA op (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk2 n) (32 + WS * 2) ++ ZdInitLibA.onbA ow (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.tk1 n) (32 + WS * 2)
                            ++ [(Z.to_N n, (p0, 32 + 1 * 5968))] ++ d_blocks d)).
      { unfold D1. rewrite ZdEndA4.d_blocks_sdA, ZdEndA4.sd_blocks_sdA. reflexivity. }
      rewrite ED. clear ED.
      rewrite (ret_pc_even A_dcStmt.A_DC_RA_H) by (unfold A_dcStmt.A_DC_RA_H; first [reflexivity | lia]).
      assert (OVX : 0 <= ZdInitLibA.ovalA ox < 2^64).
      { apply (A_dcHookC.oval_rangeC AI _ _ _ _ m2 ox (req_fa HS 2) HP2); [| unfold req_fa; lia].
        intros p' A b E. rewrite E. apply in_or_app; left. apply in_map. left; reflexivity. }
      apply A_zallocA.implMDA_prefix.
      eapply (HH RNG2 FR fc sp lo pv pd S (A0 + 32) _ m2 ZA0 0 (ZdInitLibA.ovalA ox) c1 j0 j8 j56 j64
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (wz A_dcStmt.A_DC_RA_H) gp (wz RATP_A) u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6);
        [exact GEO| exact SGEO| exact FP2| exact SFP2| exact ST2| exact MI2| exact RT2
        | exact WF2| exact ZA2| exact OP2| exact ZSV2| exact NC2| exact ZNS2
        | cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia]
        | cbv [ZRepA.hka_za ZRepA.HKA_FA A_hookStmt.A_FA_ZALLOC]; first [reflexivity | lia]| lia
        | unfold c1, src; cbn [dc_hd dc_prv dc_win dc_set dc_src c_ws c_hs c_lb]; fold WS; fold HS; fold LBS; lia
        | exact OVX| ].
      intros m3 MU3 WM3 MI3 RT3 ST3 WF3 NC3.
      apply evtF_done.
      destruct (A_dcStageC.stage_storeC AI RESV L RNG0 RNG2 d ps0 ps2 LB LBL FK m m2 m3 HA z ds dt S p gh src z0 z1
                  wsrc psrc hsrc bsrc lo sp pv pd bz kv fc _ p0 A0 (A0 + 32 + 120) (A0 + 32 + 128) _ pdj
                  CTX MID2 INS2 SGEO ltac:(lia) ltac:(lia) ltac:(lia) MU3 WM3 MI3 RT3 ST3 AEF2 PDJ2)
        as (MID3 & AEF3 & PDJ3).
      exact (A_dcAfterBC.after_bC AI RESV OKH DEQ_DC14 RDI_DC14 PH_DEQ FHH FPH FWH FSH FAILH FRETH L RNG0 RNG2 d ps0 ps2 LB LBL FK m m3 HA z ds dt S
               p gh b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc pdj j0
               ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd p0 A0 ow op ox bz kv
               _ _ _ _ _ _ _ _ _ _
               CTX B0 B1 B2 BX SGEO FP2 SFP2 MID3 AEF3 WF3 PDJ3 NC3).
  Qed.
End After.
