                                                                                                                             
                                                                                                                                                                                                                         
                                                                                                                   
                        
                                                                                                                                                                                                                       
                                              
                                                                                                                    
                                                                                                                
                                                                                                                   
                                                                                                              
                                                                                                        
                                                                                                                           
                                                                                                                 
                                                                                                                
                                                                                    
                                                                                                                     
                                                                                                                   
                                                                                                                       
                                                                                                                   
                                                                                                                      
                                                                                                                 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di6F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_deStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_de2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndDefsZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndZcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndZcA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitPostZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidZcA0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitFailU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

                                                                                                                     
                
Lemma ade_of_failA : forall (m : mem) pv S emsg opq body st wr wb9 ml W P H B,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm emsg S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.A_ZCALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.A_ZCFREE opq) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s5 body pv st wr wb9 ml W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdEndZcA.ade_cellsZ m pv S opq st B H P W /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 emsg)].
Proof.
  intros m pv S emsg opq body st wr wb9 ml W P H B ZS DS0.
  split; [| exact (ZdInitLibZcA.cells_takeA m _ _ 1 _ ZS eq_refl)].
  unfold ZdEndZcA.ade_cellsZ.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - pose proof (ZdInitLibZcA.cells_dropA m _ _ 1 8 _ ZS eq_refl eq_refl) as X.
    replace (pv + 48 + 8) with (pv + 56) in X by lia. exact X.
  - exact (ZdInitLibZcA.cells_takeA m _ _ 2 _ DS0 eq_refl).
  - exact (ZdInitLibZcA.cell_nthA m _ _ 3 16 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibZcA.cell_nthA m _ _ 16 96 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibZcA.cell_nthA m _ _ 18 112 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibZcA.cell_nthA m _ _ 19 120 _ _ DS0 eq_refl eq_refl).
Qed.

Section FailTail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).

  Theorem fail_tailA : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 : aptrA) (A0 : Z) (ow op oh ob : option (aptrA * Z * list byte))
      (body : list byte) (bz : ablock) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word),
                                                                              
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED wb ml strat = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA op ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA oh ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA ob ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA ow || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA op || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA oh || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA ob)%bool = true ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
                                                                                        
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG5 sp pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sgeo sp lo pv (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sfp RNG5 (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG5 ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.hook_ciZ CI ->
    In bz (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bz ->
                                                  
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps0 ->
    AHEAPa L RNG5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps5)
      (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.nl5A ow op oh ob p0 A0 (WSx wb * 2) (HSx ml * 2) (LBSx ml * 4)
                      ++ LB ++ LBL) ++ FK) m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.aefE m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 lo (sp - 176) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_bframe sp (A0) strat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) pv m5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 (A0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcalloc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s4 body pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA ow) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA op) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA oh)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0) 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 48) 8 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) sp a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.d2zX pv a ->
       m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))]))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.nb5A ow op oh ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) p0 (WSx wb * 2) (HSx ml * 2)
                                       (LBSx ml * 4) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitPostZcA.d2z_post0A AI ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK
         lo pv m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 176)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 y8 y9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA ob)) y11 y12 y13 y14 y15 y16 y17
               (wz (A0)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 5896))) y20 y21 (wz (A0 + 112))
               (wz (A0 + 5888)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 120))) (wz (A0 + 5896)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 A0 ow op oh ob body bz y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31
      DB B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS LE5 TRS HCI IZ Z1 Z2
      SO5 HP5 AEF5 MI5 RT5 ST5 SZ5 FR5 ZSW SHZ5 WRP5 DS5 SHS5 SHE5 KEEP5.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP5)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (ZdInitLibZcA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    assert (WSR : 512 <= WS <= 2 ^ 15).
    { unfold WS. rewrite Z.shiftl_1_l. assert (9 <= Deflate.di_wb9 wb <= 15)
        by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
      split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia. }
    assert (HSR : 256 <= HS <= 2 ^ 16)
      by (unfold HS; rewrite Z.shiftl_1_l; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= LBS <= 2 ^ 15)
      by (unfold LBS; rewrite Z.shiftl_1_l; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
    set (NLl := ZdInitLibZcA.nl5A ow op oh ob p0 A0 (WS * 2) (HS * 2) (LBS * 4)) in *.
    set (NBl := ZdInitLibZcA.nb5A ow op oh ob n p0 (WS * 2) (HS * 2) (LBS * 4)) in *.
    set (LH0 := map to_ablock (NLl ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NLl ++ LB ++ LBL) -> In (to_ablock b) LH0)
      by (intros b Hb; unfold LH0; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ZdInitLibZcA.in_nl5A ow op oh ob p0 A0 (WS * 2) (HS * 2) (LBS * 4))
      as (INS & INW & INP & INH & INB).
    fold NLl in INS, INW, INP, INH, INB.
                                                 
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 1 * 5968) HP5 (INL _ (in_or_app _ _ _ (or_introl INS))))
      as (KS & _ & TS & MS & _ & _ & _).
    unfold ab3_addr, ab3_size in KS, TS, MS. cbn [fst snd] in KS, TS, MS.
    assert (IB : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X;
          lia).
    apply IB in KS.
    assert (OVR : forall (o : option (aptrA * Z * list byte)) sz, 32 <= sz ->
              (forall p A b, o = Some (p, A, b) -> In (p, A, sz) NLl) -> 0 <= ZdInitLibZcA.ovalA o < 2^64).
    { intros [[[p A] b]|] sz S32 IN; cbn [ZdInitLibZcA.ovalA]; [| lia].
      destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, sz) HP5 (INL _ (in_or_app _ _ _ (or_introl (IN p A b eq_refl)))))
        as (K & _ & T & _).
      unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T. apply IB in K. lia. }
    pose proof (OVR ow (WS * 2) ltac:(lia) INW) as OVW. pose proof (OVR op (WS * 2) ltac:(lia) INP) as OVP.
    pose proof (OVR oh (HS * 2) ltac:(lia) INH) as OVH. pose proof (OVR ob (LBS * 4) ltac:(lia) INB) as OVB.
    clear OVR.
                                                                              
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 5968 <= lo \/ sp <= A0)) in SST.
    change (id (pv + 112 <= A0 \/ A0 + 5968 <= pv)) in SPV.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    assert (ASP : ATOP <= sp) by lia.
                                                                     
    rewrite B1, B2, B3, B4.
    rewrite (ZdInitLibZcA.frees5A ow op oh ob n (WS * 2) (HS * 2) (LBS * 4)).
                                                                                              
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res. rewrite B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B1, B2, B3, B4, ANY.
                                                 
    assert (HR5 : DeflPremA.relro_noneA m5) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP5).
    assert (ZE5 : ro_cells psegs m5 AddrAU.a_deflateInit2__2 [C8 (wz AddrAU.d_z_errmsg)]).
    { apply ExitA.ro_cells_relroA; [exact HR5| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (ZM5 : ro_cells psegs m5 (AddrAU.d_z_errmsg + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { apply ExitA.ro_cells_relroA; [exact HR5| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (ZM0 : ro_cells psegs (fun _ => None) (AddrAU.d_z_errmsg + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { apply ExitA.ro_cells_relroA; [intros i _; reflexivity| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (RNE : rng RNG5 (shadow_of (AddrAU.d_z_errmsg + 48)) 1).
    { eapply ITreeAU2.rng_fp_le; [exact LE5|].
      eapply rng_sub; [exact FIMGS| |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; vm_compute; congruence. }
                                                                      
    apply A_zallocA.implMDA_prefix.
    eapply (A_di6F.adiA_fail_ok RNG5 FR fc sp lo pv (A0) _ m5 AddrAU.f_zcalloc AddrAU.f_zcfree 0
              (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) (ZdInitLibZcA.ovalA ow)
              (ZdInitLibZcA.ovalA op) (ZdInitLibZcA.ovalA oh) (ZdInitLibZcA.ovalA ob) AddrAU.d_zutil____str__6 body
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact GEO| exact FP| exact SGEO| exact SFP| exact ST5| exact MI5| exact RT5| exact FR5| exact ZSW| exact SHZ5
      | exact DS5| exact SHS5| exact ZE5| exact ZM5| lia| exact SHE5| exact RNE| exact MLR
      | lia| lia| lia| lia| exact (ZdInitLibZcA.nul_ofA ow op oh ob ANY)| ].
    intros mF a1 a2 a3 a4 a5 a6 a7 MUF WMF MIF RTF STF BFF ZSF SHZF DSF SHSF.
    apply evtF_done. cbv beta.
                                                                     
    assert (FWF : Forall (ZdInitOkA2.kiv NLl pv sp) [(A0 + 8, A0 + 12); (A0 + 16, A0 + 32);
                                                      (pv + 48, pv + 56)]).
    { unfold ZdInitOkA2.kiv.
      apply Forall_cons; [left; exists p0, A0, (1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
      apply Forall_cons; [left; exists p0, A0, (1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil]. }
    assert (HPF : AHEAPa L RNG5 (psa_m ps5) LH0 mF).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 mF _ HP5 MUF WMF _).
      apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 1 * 5968));
        (split; [apply INL; apply in_or_app; left; exact INS|]); cbn; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 1 * 5968));
        (split; [apply INL; apply in_or_app; left; exact INS|]); cbn; lia|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists bz.
      split; [exact (ZdInitMidZcA0.in_bzA NLl LB LBL FK bz IZ)| lia]. }
    assert (HPF' : AHEAPa L RNG5 (psa_m ps5) (map to_ablock (LB ++ NLl ++ LBL) ++ FK) mF).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HPF).
      unfold LH0. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
    destruct (ade_of_failA mF pv (A0) AddrAU.d_zutil____str__6 0 body 666 _ _ _ _ _ _ _ ZSF DSF) as [CELLS MSGF].
    assert (STOK : A_drkStmt.drk_status_ok 666)
      by (unfold A_drkStmt.drk_status_ok; right; right; right; right; right; right; right; left; reflexivity).
    assert (INSL : In (p0, A0, 1 * 5968) (NLl ++ LBL)) by (apply in_or_app; left; exact INS).
    destruct (ZdInitEndZcA2.ade_geo_fpZ AI L RNG5 (psa_m ps5) LB (NLl ++ LBL) FK mF bz (p0, A0, 1 * 5968) (sp - 176) lo
                pv HPF' IZ INSL Z1 Z2 PV0 PV8 PVR PVI (proj1 (proj2 (proj2 FP))) (proj2 (proj2 (proj2 FP)))
                ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia) LOA
                ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia)
                ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia) (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK)
                (proj1 FP))
      as (GEOd & FPd & BZ0 & BZT & _ & _ & _).
    unfold ab3_addr in GEOd, FPd. cbn [fst snd] in GEOd, FPd.
                                                             
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HPF
                  (ZdInitMidZcA0.in_bzA NLl LB LBL FK bz IZ)) as (_ & _ & BZA).
    assert (PVL : pv + 112 <= lo) by lia.
                                                                                   
    assert (SHZF' : shz0 psegs mF pv 112) by exact SHZF.
    destruct (ZdInitLibZcA.oslots5A ow op oh ob n p0 A0 (WS * 2) (HS * 2) (LBS * 4) (d_blocks d) LBL AN0
                ltac:(lia)) as (OSB & OSH & OSP & OSW & OSS).
    fold NBl NLl in OSB, OSH, OSP, OSW, OSS.
    assert (NDN : List.NoDup (map fst (NBl ++ d_blocks d)))
      by exact (ZdInitLibZcA.nodup_nb5A ow op oh ob n p0 _ _ _ (d_blocks d) AN0 ltac:(lia) IDS).
    assert (NDF : List.NoDup (ZdInitEndDefsZcA.ofrees (ZdInitLibZcA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) (LBS * 4))
                                (ZdInitLibZcA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) (HS * 2))
                                (ZdInitLibZcA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) (WS * 2))
                                (ZdInitLibZcA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) (WS * 2)) (Z.to_N n))).
    { rewrite (ZdInitLibZcA.ofrees_nb5A ow op oh ob n p0). fold NBl.
      pose proof (ZdInitLibZcA.nodup_nb5A ow op oh ob n p0 (WS * 2) (HS * 2) (LBS * 4) [] AN0 ltac:(lia)
                    (ArmSpecA.ids_ok_nil n)) as X.
      rewrite app_nil_r in X. exact X. }
                                                                                      
    eapply (A_hookF.implMDA_bindD RNG5).
    { eapply (ZdInitEndZcA2.dend_owalkA AI RESV L RNG5 _ ps5 LB (NLl ++ LBL) FK mF
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (sp - 176) lo pv 0 666 bz
                (p0, A0, 1 * 5968) (Z.to_N n) (ZdInitLibZcA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) (LBS * 4))
                (ZdInitLibZcA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) (HS * 2))
                (ZdInitLibZcA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) (WS * 2))
                (ZdInitLibZcA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) (WS * 2))).
      - exact HPF'.
      - rewrite ZdEndA4.d_blocks_sdA. exact (ZdInitLibZcA.lbl_rel_nb5A ow op oh ob n p0 A0 _ _ _ _ _ LREL).
      - rewrite ZdEndA4.d_blocks_sdA. exact NDN.
      - exact MIF.
      - exact STF.
      - exact RTF.
      - exact LOA.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia.
      - clear - SP16; Z.div_mod_to_equations; lia.
      - lia.
      - exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK).
      - exact (proj1 FP).
      - exact TRS.
      - exact IZ.
      - exact Z1.
      - exact Z2.
      - exact PV8.
      - lia.
      - exact GEOd.
      - exact FPd.
      - exact PVL.
      - exact SHZF'.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSS.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSB.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSH.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSP.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSW.
      - exact NDF.
      - unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - rewrite !ZdInitLibZcA.oval_entA. exact CELLS.
      - exact STOK. }
                                                                                                            
    intros [] D5 st5 RNG6 ms5 (ED5 & LE6 & m1 & m6 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA6 & SO6 & MI6 & ST6 & RT6 & KP6
                                & ZC6 & SZ6).
    cbn [snd] in ED5. subst D5 ms5.
    rewrite ZdEndA4.d_blocks_sdA, (ZdInitLibZcA.ofrees_nb5A ow op oh ob n p0) in HA6, KP6.
    fold NBl in HA6, KP6.
    destruct (ZdInitLibZcA.front_remsA NBl NLl (d_blocks d) LBL (ZdInitLibZcA.lbl_rel_nb5A0 ow op oh ob n p0 A0 _ _ _))
      as [EB EL].
    rewrite EL in HA6, KP6.
    apply A_zallocA.implMDA_modify_ret.
                                     
    match type of FR1 with A_deStmt.adeA_frame ?a _ ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 =>
      assert (FR6 : A_deStmt.adeA_frame a m6 c1 c2 c3 c4 c5 c6 c7 c8)
        by (unfold A_deStmt.adeA_frame in *; eapply (ZdEndA2.rw_cells_pres_stkA AI); [exact KP6| exact FR1| lia| lia
                                                                                      | cbn; lia]) end.
                                                            
    eapply evtF_cut; cycle 1. { intros ms' HX. exact HX. }
                                                                                                                   
    pose proof (ZdInitMidZcA0.in_bzA [] LB LBL FK bz IZ) as IZ6. cbn [app] in IZ6.
    pose proof GEOd as (_ & _ & _ & SPLd & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA6) as SCF6.
    eapply A_de2F.adeA_ret_ok; [exact GEOd| exact (ZdEndZcA.adeA_fpz_fpkZ AI L RNG5 RNG6 _ _ m6 bz (sp - 176) pv _ LE6 SCF6
                                                     HA6 IZ6 Z1 Z2 SPLd FPd)
                               | exact ST6| exact MI6| exact RT6| exact FR6| exact ZC6| exact SZ6| exact STOK| ].
    intros m7 b1 MU7 WM7 MI7 RT7 ST7 ZS7 SZ7. cbv beta.
    rewrite (ret_pc_even A_diStmt.A_DI_RA_E) by (unfold A_diStmt.A_DI_RA_E; lia).
    assert (FP6 : A_diStmt.adiA_fp RNG6 sp pv).
    { destruct FP as (F1 & F2 & F3 & F4).
      pose proof GEO as (_ & _ & _ & G4 & _).
      destruct (ZdEndA2.blk_rng_fpkA AI L RNG5 RNG6 _ _ m6 bz pv 112 14 LE6 SCF6 HA6 IZ6
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; lia)
                  F3 F4) as (R3 & R4).
      refine (conj _ (conj _ (conj R3 R4))).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F1|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F2|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in G4. lia. }
    unfold A_diStmt.adiA_bframe in BFF.
    match type of BFF with A_diStmt.adiA_frame _ _ ?c0 ?c8 ?c16 ?c24 ?c32 ?c40 ?c48 ?c56 ?c64
                             ?x1 ?x8 ?x9 ?x18 ?x19 ?x20 ?x21 ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 =>
      assert (BF7 : A_diStmt.adiA_frame sp m7 c0 c8 c16 c24 c32 c40 c48 c56 c64
                      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) end.
    { unfold A_diStmt.adiA_frame in *.
      pose proof (rw_cells_transport psegs _ mF m1 _ _ BFF MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; lia)) as X1.
      pose proof (ZdEndA2.rw_cells_pres_stkA AI _ _ m1 m6 _ _ KP6 X1 ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as X6.
      exact (rw_cells_transport psegs _ m6 m7 _ _ X6 MU7 WM7
               ltac:(unfold id in PVS; cbn [disjoint_from cells_size csize]; repeat split; lia)). }
    eapply (A_di6F.adiA_fret_ok RNG6 FR fc sp lo pv); [exact GEO| exact FP6| exact ST7| exact MI7| exact BF7| ].
    intros ST8.
                                            
    assert (HP7 : AHEAPa L RNG6 (psa_m st5) (map to_ablock (LB ++ LBL) ++ FK) m7).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 _ HA6 MU7 WM7 _).
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists bz.
      split; [exact (ZdInitMidZcA0.in_bzA [] LB LBL FK bz IZ)| lia]. }
    assert (AEF7 : ZdInitLibZcA.aefE m7 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
    { eapply (ZdInitLibZcA.aefE_munchI _ m6 m7 _); [| exact MU7| exact WM7|].
      2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      eapply (ZdInitLibZcA.aefE_presZ AI _ _ m1 m6 _); [| exact HCI| exact KP6].
      eapply (ZdInitLibZcA.aefE_munchI _ mF m1 _); [| exact MU1| exact WM1|].
      2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      eapply (ZdInitLibZcA.aefE_munchI _ m5 mF _); [exact AEF5| exact MUF| exact WMF|].
      intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (SZ7' : stk_shz0 psegs m7 sp 8192).
    { unfold stk_shz0 in *.
      assert (BF : forall x, SHB <= x < HIGHMEM_LO ->
                     outside [(A0 + 8, A0 + 12); (A0 + 16, A0 + 32); (pv + 48, pv + 56)] x).
      { intros x Hx. pose proof SAM as SAM'. pose proof PVR as PVR'. cbn [outside].
        unfold amem_rng, A_diStmt.DI_SIZE, SHB, HIGHMEM_LO in SAM', PVR', Hx. repeat split; try exact I; lia. }
      pose proof (A_u32.shz0_munch psegs _ m5 mF (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BF SZ5 MUF) as SZF.
      pose proof (A_u32.shz0_munch psegs [(sp - 176 - 64, sp - 176)] mF m1 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(intros x Hx; cbn [outside]; split; [lia| exact I]) SZF MU1) as SZ1.
      assert (SZ6' : shz0 psegs m6 (sp - 8192) 8192).
      { eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ1|].
        intros a Ha.
        exact (proj1 (KP6 (shadow_of a)
                        ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
                        (ZdInitOkA2.shadow_client2A AI _ _ a ltac:(lia)))). }
      exact (A_u32.shz0_munch psegs [(pv + 56, pv + 64)] m6 m7 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia)
               ltac:(intros x Hx; pose proof PVR as PVR'; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in PVR', Hx;
                     split; [lia| exact I]) SZ6' MU7). }
    assert (MSG7 : rw_cells psegs m7 (pv + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { pose proof (rw_cells_transport psegs _ mF m1 _ _ MSGF MU1 WM1
                    ltac:(unfold id in PVS; cbn [disjoint_from cells_size csize]; repeat split; lia)) as X1.
      pose proof (ZdEndA2.rw_cells_pres_blkA AI _ _ m1 m6 _ _ bz KP6 X1 (ZdInitMidZcA0.in_bzA [] LB LBL FK bz IZ)
                    ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia)
                    ltac:(pose proof PVR as PVR2; unfold amem_rng, SHB in PVR2; cbn; lia)) as X6.
      exact (rw_cells_transport psegs _ m6 m7 _ _ X6 MU7 WM7
               ltac:(cbn [disjoint_from cells_size csize]; repeat split; lia)). }
    assert (KEEP7 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
              ~ ZcHkStmtA.d2zX pv a ->
              m7 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m7 (wa a) <> None)).
    { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
      assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
      destruct (KP6 a Ha (ZdInitOkA2.aclient_lower2A AI _ sp (sp - 176 - 64) a ltac:(lia) HC)) as [E6 W6].
      split; [| intros X; apply WM7, W6, WM1, WMF, W5, X].
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m6 m7 _ sp pv a HP5 ASP MU7
                 ltac:(unfold ZdInitOkA2.kiv; apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil])
                 Ha HC NP).
      rewrite E6.
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 mF m1 _ sp pv a HP5 ASP MU1
                 ltac:(unfold ZdInitOkA2.kiv; apply Forall_cons; [right; right; cbn [fst snd]; lia| apply Forall_nil])
                 Ha HC NP).
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m5 mF _ sp pv a HP5 ASP MUF FWF
                 Ha HC NP).
      exact E5. }
                                                                                                           
    assert (WR7 : wr_at psegs m7 pv 112).
    { pose proof (wr_at_transport psegs m1 m6 pv 112) as _.
      pose proof (wr_at_transport psegs mF m1 pv 112 (wr_at_transport psegs m5 mF pv 112 WRP5 WMF) WM1) as (W0 & W1 & W).
      apply (wr_at_transport psegs m6 m7 pv 112); [| exact WM7].
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (KP6 (pv + i) ltac:(lia)) as [_ WV].
      - right; right; left. exists bz. split; [exact (ZdInitMidZcA0.in_bzA [] LB LBL FK bz IZ)| lia].
      - apply WV, W. lia. }
                                              
    unfold ZdInitPostZcA.d2z_post0A. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
    rewrite USP.
    rewrite ZdEndA4.d_blocks_sdA, (ZdInitLibZcA.ofrees_nb5A ow op oh ob n p0). fold NBl.
    rewrite EB, ZdEndA4.sd_blocks_sdA.
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE5 LE6)|].
    do 14 eexists. exists FR, fc, m7, (@nil (N * (aptrA * Z))), (@nil ablk3).
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [reflexivity|].
    split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; change (d_alloc_n d) with n; lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split; [exact HP7|].
    split; [rewrite SO6; exact SO5|].
    split; [exact (proj1 AEF7)|].
    split; [exact MI7|]. split; [exact RT7|]. split; [exact (proj2 AEF7)|]. split; [exact ST8|]. split; [exact SZ7'|].
    split; [exact KEEP7|].
    split; [exact WR7|].
    split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR]; lia|].
    split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR Z_OK]; lia|].
    split; reflexivity.
  Qed.
End FailTail.
