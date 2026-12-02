                                                                                                                   
                                                                                                                                                                                                             
                                                                                                                   
                        
                                                                                                                     
                                                                                                                 
                                                                                                                   
                                                                         
                                                                                                                
                                                                                                           
                                                                                  
                                                                                      
                                                                                                                  
                                                                                                                     
                                                                                  
                                                                                                                 
                                                                                                                     
                                                                                
                                                                                                                    
                                                                                                         
                                                                       
                                                                                                                   
                                                                                                                
                                                                                                                 
                             
                                                                                                                      
                                                                                                          
                                                                                                          
                                                                                                                 
                                                                                                                   
                                                                                                                   
                                                                           
                                                                                       
                                                                                                                  
           
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier
  InflateIeqApi InflateHead GzHeader.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wSrepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require B_i1Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require B_i1F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcIInitKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcIInitKitAC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac clear_nonarith := repeat match goal with H : ?T |- _ =>
  lazymatch T with _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | _ \/ _ => fail
  | _ <> _ => fail | _ => lazymatch type of T with Prop => clear H end end end.
Local Ltac clear_nonarith_but K := repeat match goal with H : ?T |- _ =>
  lazymatch T with _ <= _ => fail | _ < _ => fail | @eq Z _ _ => fail | _ /\ _ => fail | _ \/ _ => fail
  | _ <> _ => fail | _ => lazymatch type of T with Prop => tryif constr_eq H K then fail else clear H end end end.

                                                                          
Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
                                                                                                                           
Local Ltac tr4 X m' MU WM := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m' a cs)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.
Local Ltac tr3s X m' MU WM := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_3" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m' a cs)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.
                                     
Local Ltac outK := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia.
                                                                                             
Local Ltac ung H F a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.unglueA in H; destruct H as [F H]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.
                                            
Local Ltac zrecast H := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; repeat split; reflexivity| cbn; reflexivity
                                                           | cbn; reflexivity].
                                           
Local Ltac gl X := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.glueA; [at_addr X| reflexivity| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ]].
                                                                                                                    
Local Ltac crange b INB p A :=
  try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
  first [ left; left; lia
        | right; left; exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176);
          split; [left; reflexivity| cbn; lia]
        | right; left; exists b; split; [right; exact INB| lia]
        | right; right; left;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          rewrite !Z.shiftr_div_pow2 by lia; clear_nonarith; Z.div_mod_to_equations; lia ].
                                                                                                                       
                      
Local Ltac zs2 X m1 m2 MU1 WM1 HPR AI INB NXF := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_2" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m2 a cs)
    by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.hpres_rw_cellsA AI); [exact HPR| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU1| exact WM1|]|];
        [ cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          repeat split; try exact I; lia
        | intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
          split; [right; right; left; eexists; split; [exact INB| lia]| apply NXF; lia]]) end.

                                                         
Lemma in_zcA : forall (LB LBL : list ablk3) (FK : list ablock) b,
  In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK).
Proof.
  intros LB LBL FK b H. apply in_app_or in H. apply in_or_app.
  destruct H as [H|H]; [left; rewrite map_app; apply in_or_app; left; exact H| right; exact H].
Qed.

                                                                                                                   
                                                        
Lemma win_keepA : forall (m1 m2 : mem) pv,
  0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 (pv + 40) 16 ->
  (forall a, pv - 16 <= a < pv + 112 ->
     wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m2 (pv + 40) 16.
Proof.
  intros m1 m2 pv P0 P8 PR (AR & NL & RLO & RHI & R0 & R1 & RL & RH & SW) KW.
  pose proof PR as PR'. unfold amem_rng, HIGHMEM_LO, SHB in PR'.
  split; [exact AR|]. split; [exact NL|].
  exists (64 * ((pv + 40) / 64)), (64 * ((pv + 40 + 16 + 63) / 64)).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in SW |- *.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SW |- *.
  destruct SW as (W0 & W1 & W).
  unfold nshz, shadow_of, SHB in W0, W1, W |- *.
  rewrite !Z.shiftr_div_pow2 in W0 by lia. rewrite !Z.shiftr_div_pow2 in W1 by lia.
  rewrite !Z.shiftr_div_pow2 in W by lia. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8 in W0, W1, W |- *.
  assert (NN1 : 0 <= (RLO + (RHI - RLO) - 1) / 8 - RLO / 8 + 1) by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id in W1, W by exact NN1.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  remember (64 * ((pv + 40) / 64) + 8 * i) as a eqn:Ea.
  assert (EA : 64 * ((pv + 40) / 64) / 8 + 2147450880 + i = a / 8 + 2147450880)
    by (Z.div_mod_to_equations; lia).
  rewrite EA.
  assert (HA : pv - 16 <= a < pv + 112) by (Z.div_mod_to_equations; lia).
  pose proof (KW a HA) as K. unfold shadow_of, SHB in K. rewrite Z.shiftr_div_pow2 in K by lia.
  change (2 ^ 3) with 8 in K. apply K.
  replace (a / 8 + 2147450880) with (RLO / 8 + 2147450880 + (a / 8 - RLO / 8)) by lia.
  apply W. Z.div_mod_to_equations. lia.
Qed.

Section ZcIInitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis ACI_ERRNO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.zc_ci_errnoA AI.

  Theorem inflateInit__zcA_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.inflateInit__zcA AI RESV.
  Proof.
    unfold ZcHkStmtIA.inflateInit__zcA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc lo pv vp nin j1 j2 HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ERR ST LOA LOH LOS SPT SP16 SZ0 TP RA2
           FRM0 U1 U2 VPI VB VSH ZS PV8 PV0 SHZ PVR PVI PVS PVB AW WSR FSTK FSTKS FIMG FIMGS FPV FPVS.
                        
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold ZcHkStmtIA.IIZ_LO_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS.
    unfold ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A in SZ0.
    unfold A_i2wStmt.ZSTRM_SIZE_A in *.
                                                                                                                  
                                     
    change (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS)
      with (fun hk : zhooks zghost => sbind (zalloc hk 1 SIZEOF_inflate_state) (fun r => A_i2ModelA.i2k DEF_WBITS r hk)).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_zc G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state)
              (fun r (hk : zhooks zghost) => A_i2ModelA.i2k DEF_WBITS r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite A_i2ModelA.i2k_runA in E |- *. injection E as <- <-. cbn.
      rewrite app_nil_r. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (A_i2ModelA.i2k_runA req_zc G0 DEF_WBITS b t sc cf [])). }
                                
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    pose proof ZS as ZSW0. destruct ZSW0 as [_ WRP0].
    unfold ZcHkStmtIA.ziz_strm0A in WRP0. cbn [cells_size csize Nat.add] in WRP0. change (Z.of_nat 112) with 112 in WRP0.
    destruct (ZcIInitKitA.zc_splitA m pv nin j1 j2 ZS)
      as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & ZSW & Z88 & Z96 & Z104 & R16 & R40 & R48 & R56 & R96).
    destruct VSH as (vk & VSK & VOK & VKR).
    destruct ERR as (errv & ERR).
    destruct PVB as (b & Hb & PB1 & PB2).
    pose proof (in_zcA LB LBL FK b Hb) as INB.
    assert (FIMG' : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of vp) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; clear_nonarith; Z.div_mod_to_equations; lia. }
    assert (GEO : B_i1Stmt.bi1_geo spZ lo pv).
    { unfold B_i1Stmt.bi1_geo;
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj PVR (conj _ (conj _ _)))))))));
        unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO; lia. }
    assert (FP0 : B_i1Stmt.bi1_fp RNG spZ pv).
    { unfold B_i1Stmt.bi1_fp; refine (conj FIMG' (conj _ (conj FPV FPVS')));
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| |];
          unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia. }
                                                                                                                         
    eapply (B_i1F.bi1Z_enter_ok RNG FR fc spZ lo pv _ m vp vk (bv8 j1 36) (bv8 j1 44) 0);
      [ exact GEO| exact FP0| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| exact R48| exact R56| lia
      | exact VPI| exact VB| exact VSK| exact VOK| exact VKR
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG'| lia| lia]
      | exact FVS
      | ].
    intros m1 a4' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1.
    apply evtF_done.
                                                                  
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left; left; lia.
      - right; left. exists b. split; [exact INB| lia].
      - right; left. exists b. split; [exact INB| lia]. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
    assert (ERR1 : rw_cells psegs m1 RERRNO_A [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1|].
      cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold RERRNO_A.
      repeat split; try exact I; lia. }
                                                                                                                      
                         
    assert (AUNW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m1 L RNG lo
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC (wz (spZ - 80)) (wz (pv + 80))
                     (wz B_i1Stmt.A_I1_RA_ZA) []).
    { left. rewrite !unsigned_lit by (try unfold B_i1Stmt.A_I1_RA_ZA; lia).
      split; [lia|].
      split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; intros (X & _); lia|].
      split; [cbn; lia|].
      split; [exact U2| exact FSTK]. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (ZcHookAW.zc_zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact ACI_ERRNO| exact MI1| exact ST1| exact LOA
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; lia
        | lia| lia| exact AUNW
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by (unfold B_i1Stmt.A_I1_RA_ZA; lia); unfold B_i1Stmt.A_I1_RA_ZA; lia
        | rewrite unsigned_lit by (unfold B_i1Stmt.A_I1_RA_ZA; lia);
          unfold B_i1Stmt.A_I1_RA_ZA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; lia
        | exact RT1| exists errv; exact ERR1| exact AEF1| exact SCH| lia| exact CFG| lia
        | cbv [A_iinitStmt.II_STATE_SIZE]; lia
        | cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX A_iinitStmt.II_STATE_SIZE]; lia
        | exact FSTK| exact FIMG']. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold ZcHookA.zc_zalloc_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4'' & a5'' & a6'' & a7' & t3' & t4' & t5' & t6' & m2 & nb & NL
                       & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & ERR2 & HPR).
    subst ms1.
                                                                   
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_zc G0
                    (fun hk : zhooks zghost => A_i2ModelA.i2k DEF_WBITS o hk) d1 _ _ RNG1 st1 _ _
                    (A_i2ModelA.i2k_runA req_zc G0 DEF_WBITS o _ _ _ []))).
    cbn [zg_log zg_tick].
                                                             
    unfold B_i1Stmt.bi1_frame in *.
    assert (NXF : forall x, AddrAU.img_hi <= x -> ~ ZcHkStmtIA.zcXA x)
      by (intros x Hx; unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A; lia).
                                                                                              
    assert (FRM2 : rw_cells psegs m2 (spZ - 80)
                     [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FRM1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| apply NXF; lia]. }
    assert (FP1 : B_i1Stmt.bi1_fp RNG1 spZ pv).
    { destruct FP0 as (FQ1 & FQ2 & FQ3 & FQ4).
      refine (conj _ (conj _ (conj _ _))); eapply ITreeAU2.rng_fp_le; first [exact FPLE1| eassumption]. }
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    assert (UZA : ret_pc (wz B_i1Stmt.A_I1_RA_ZA) = wz B_i1Stmt.A_I1_RA_ZA)
      by (apply ret_pc_even; unfold B_i1Stmt.A_I1_RA_ZA; lia).
    rewrite UZA.
                                                          
    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ ZcHkStmtIA.iizX pv a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold ZcHkStmtIA.iizX in NX.
      assert (NP : ~ (pv + 12 <= a < pv + 112)) by (intros X; apply NX; left; exact X).
      assert (O1 : outside [(spZ - 80, spZ); (pv + 48, pv + 56); (pv + 64, pv + 88)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I;
          clear - X NP PVS LOS LOA; lia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 80) a ltac:(lia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegs m2 spZ 8192).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [lia| lia| lia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 80) a ltac:(lia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) SC ltac:(apply NXF; unfold SHB in SR; lia)) as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; lia|].
      pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. cbn [outside fst snd]. unfold SHB in SR.
      repeat split; try exact I; lia. }
                                                                                                     
    zs2 Z0 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z8 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z16 m1 m2 MU1 WM1 HPR AI INB NXF.
    zs2 Z24 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z32 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z40 m1 m2 MU1 WM1 HPR AI INB NXF.
    zs2 Z88 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z96 m1 m2 MU1 WM1 HPR AI INB NXF. zs2 Z104 m1 m2 MU1 WM1 HPR AI INB NXF.
    assert (ZSW_2 : rw_cells psegs m2 (pv + 48) (A_iinitStmt.aii_strm 0 (bv8 j1 44) AddrAU.f_zcalloc AddrAU.f_zcfree 0)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact ZSW1|].
      intros x Hx. cbn [cells_size csize A_iinitStmt.aii_strm Nat.add] in Hx.
      split; [right; right; left; eexists; split; [exact INB| lia]| apply NXF; lia]. }
    assert (WRP2 : wr_at psegs m2 pv 112).
    { pose proof (wr_at_transport psegs m m1 pv 112 WRP0 WM1) as (W0 & W1 & W).
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (HPR (pv + i) ltac:(lia) ltac:(right; right; left; eexists; split; [exact INB| lia]) ltac:(apply NXF; lia))
        as [_ WV].
      apply WV, W. lia. }
    destruct o as [[bk gr]|].
    2: {
                                                             
      destruct HNB as [-> ->]. cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      eapply (B_i1F.bi1_za0_ok RNG1 FR fc spZ lo pv _ m2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| ].
      intros STF.
      unfold ZcHkStmtIA.iiz_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m2, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP2|]. split; [exact PSO|]. split; [exact AEF2|].
      split; [exact MI2|]. split; [exact RT2|]. split; [exact ERR2|]. split; [exact STF|].
      split; [unfold ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A; exact SZ02|].
      split; [exact KEEP2|]. split; [exact WRP2|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR]; lia|].
      split; [cbv [zr_rc zret0 Z_MEM_ERROR Z_OK]; lia| split; reflexivity]. }
                                                     
    destruct HNB as (EB & p & A & -> & ->).
    cbv [SIZEOF_inflate_state A_iinitStmt.II_STATE_SIZE] in *.
    assert (RQ : req_zc 1 7176 = 7176) by (vm_compute; reflexivity).
    rewrite RQ in *.
    destruct (HBLK _ (or_introl eq_refl)) as ((body & BODY) & FRB & FRBS).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in BODY, FRB, FRBS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A 7176 HP2 (or_introl eq_refl))
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
                                                        
    assert (APV : pv + 112 <= A \/ A + 7176 <= pv).
    { assert (I1 : In b ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176]
                          ++ map to_ablock (LB ++ LBL) ++ FK)) by (right; exact INB).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176 <> b).
      { assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176
                                 :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
        apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. intros E. apply NI. rewrite E. exact INB. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 (or_introl eq_refl) I1 NE)
        as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      lia. }
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    assert (LBODY : length body = 7176%nat) by (destruct BODY as [[[W _] _] _]; exact W).
    pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'.
    assert (SHS : shz0 psegs m2 A 7176).
    { eapply (shz0_of_ablockA m2 A 7176 A 7176 ASH); lia. }
                                                                                                                      
                        
    assert (SHK : forall a, pv - 16 <= a < pv + 112 ->
              m2 (Mem.wa (shadow_of a)) = m1 (Mem.wa (shadow_of a))
              /\ (wview psegs m1 (Mem.wa (shadow_of a)) <> None -> wview psegs m2 (Mem.wa (shadow_of a)) <> None)).
    { intros a Ha. destruct b as [k A0 n0]. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in PB1, PB2.
      destruct k as [p0|cls].
      - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP1 INB
                    HP2 (or_intror INB) ltac:(lia)) as [E W].
        split; [exact E| intros _; exact W].
      - assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
        apply HPR; [unfold SHB in SR; lia| | apply NXF; unfold SHB in SR; lia].
        right; right; right. exists a. split.
        + right; right. exists cls, A0, n0. split; [exact INB| lia].
        + symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of. }
    assert (SHZ2 : shz0 psegs m2 pv 112).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [lia| exact PV8| lia| exact SHZ1|].
      intros a Ha. exact (proj1 (SHK a ltac:(lia))). }
    assert (AW2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m2 (pv + 40) 16).
    { apply (win_keepA m1 m2 pv PV0 PV8 PVR (A_uwbodyF.asan_win_wmono m m1 (pv + 40) 16 AW WM1)).
      intros a Ha. exact (proj2 (SHK a Ha)). }
                                                                                                                  
                                                                  
    assert (BWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m2 A 7176
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG1 A 7176).
    { destruct RRG as (RLO & RHI & RL0 & RH0 & RLA & RHA & RRNG & RWR).
      apply (A_i2wSrepA.blk_winA RNG1 m2 A 7176 RLO RHI RL0 RH0); [lia| lia| lia| lia| lia| | exact RRNG| exact RWR].
      unfold amem_rng, HIGHMEM_LO, SHB. lia. }
    destruct BWS as [AWS WSS].
    assert (STA : B_i1Stmt.bi1_state RNG1 spZ pv A).
    { unfold B_i1Stmt.bi1_state, B_i1Stmt.I1_BELOW, amem_rng, HIGHMEM_LO, SHB.
      cbv [A_iinitStmt.II_STATE_SIZE SIZEOF_inflate_state].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ WSS))))))));
        try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FRB| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FRBS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; clear_nonarith; Z.div_mod_to_equations; lia. }
                                                                                                                   
    assert (SZH2 : stk_shz0 psegs m2 (spZ - 80) (144 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - 8192) 8192);
        [lia| lia| lia| lia| lia| exact SZ02]. }
                                                             
    assert (NEWX : forall a, A <= a < A + 7176 ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
      - destruct X as (bb & Hbb & R).
        assert (NE2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p)
                        A 7176 <> bb).
        { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176
                                   :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
          apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. rewrite E. exact Hbb. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror Hbb) NE2) as DJ.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. Z.div_mod_to_equations. lia. }
                                                                                                                       
                                                                                   
    assert (OKB : A_i2ModelA.ir2_okb DEF_WBITS = true) by (vm_compute; reflexivity).
    assert (OK : A_ir2Stmt.ir2_ok DEF_WBITS) by (apply A_i2ModelA.ir2_okb_iff; exact OKB).
    pose proof (ir2_ok_rangesA DEF_WBITS OK) as (WRR & WR).
    cbn [A_i2ModelA.i2k_log A_i2ModelA.i2k_res]. rewrite OKB. cbn [app rev].
    apply (implMDA_nolog_retA RESV). cbv beta iota.
    eapply (B_i1F.bi1_zaS_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
              RNG1 FR fc spZ lo pv A _ m2 (bv8 j1 44) AddrAU.f_zcalloc AddrAU.f_zcfree 0 body
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
      [ exact GEO| exact FP1| exact STA| exact ST2| exact MI2| exact RT2| exact SZH2| exact FRM2| exact ZSW_2
      | exact SHZ2| lia| lia| reflexivity| lia| exact BODY| exact LBODY| exact SHS| exact AWS
      | ].
    intros m3 t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZH3 FRM3 ZSW3 SHZ3 SC SHS3.
    cbv [A_iinitStmt.II_STATE_SIZE] in MU3, SHS3.
                                                                                  
    tr3s Z0_2 m3 MU3 WM3. tr3s Z8_2 m3 MU3 WM3. tr3s Z16_2 m3 MU3 WM3. tr3s Z24_2 m3 MU3 WM3. tr3s Z32_2 m3 MU3 WM3.
    tr3s Z40_2 m3 MU3 WM3. tr3s Z88_2 m3 MU3 WM3. tr3s Z96_2 m3 MU3 WM3. tr3s Z104_2 m3 MU3 WM3.
    destruct (aii_cellsA m3 (pv + 48) 0 A AddrAU.f_zcalloc AddrAU.f_zcfree 0 ZSW3) as (W48 & W56 & W64 & W72 & W80).
                                                                                                                   
                                                                                                                  
                                                    
    pose proof SC as SCf.
    unfold A_i2Stmt.ai2_zstate, A_i2Stmt.ai2_z in SC.
    ung SC F0 (A + 8). ung SC F8 (A + 12). ung SC F12 (A + 16). ung SC F16 (A + 20). ung SC F20 (A + 24).
    ung SC F24 (A + 64). ung SC F64 (A + 68). ung SC F68 (A + 72). ung SC F72 (A + 168). ung SC F168 (A + 808).
    ung SC F808 (A + 1384). ung SC F1384 (A + 4272). ung SC F4272 (A + 7160).
    assert (F12c : rw_cells psegs m3 (A + 12) [C4 (Z_to_bv 64 0)]) by zrecast F12.
    assert (F16c : rw_cells psegs m3 (A + 16) [C4 (Z_to_bv 64 0)]) by zrecast F16.
    assert (F20c : rw_cells psegs m3 (A + 20) [C4 (Z_to_bv 64 0)]) by zrecast F20.
    assert (F64c : rw_cells psegs m3 (A + 64) [C4 (Z_to_bv 64 0)]) by zrecast F64.
    assert (F68c : rw_cells psegs m3 (A + 68) [C4 (Z_to_bv 64 0)]) by zrecast F68.
    assert (F24c : rw_cells psegs m3 (A + 24)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]) by zrecast F24.
    assert (F72c : rw_cells psegs m3 (A + 72)
                     [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 12 (repeat (Z_to_bv 8 0) 12);
                      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0)])
      by zrecast F72.
    assert (F7160c : rw_cells psegs m3 (A + 7160)
                       [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 8 (repeat (Z_to_bv 8 0) 8)]) by zrecast SC.
    ung F24c H24 (A + 28). ung F24c H28 (A + 32). ung F24c H32 (A + 36). ung F24c H36 (A + 48).
    ung F72c G72 (A + 76). ung F72c G76 (A + 80). ung F72c G80 (A + 84). ung F72c G84 (A + 88). ung F72c G88 (A + 96).
    ung F72c G96 (A + 104). ung F72c G104 (A + 108). ung F72c G108 (A + 120). ung F72c G120 (A + 128).
    ung F72c G128 (A + 136). ung F72c G136 (A + 160).
    ung F7160c H7160 (A + 7164). ung F7160c H7164 (A + 7168).
                                                                                                              
                                                  
    assert (AW3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m3 (pv + 40) 16)
      by exact (A_uwbodyF.asan_win_wmono m2 m3 (pv + 40) 16 AW2 WM3).
    assert (WSR1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG1 (pv + 40) 16)
      by exact (ITreeAU2.rng_fp_le _ _ _ _ FPLE1 WSR).
                                                                                                                      
                                                                                                                        
                                                                                   
    eapply evtF_cut; cycle 1.
    { intros ms' HX. exact HX. }
    eapply (A_ir2F.air2A_run_ok MSETF RNG1 FR fc (spZ - 80) lo pv A DEF_WBITS _ m3
              (bv8 j1 4) (bv8 j1 28) 0 AddrAU.f_zcalloc AddrAU.f_zcfree 0 (ZcU2DtU.dt_of j2) (bv8 j2 8)
              16180 0 0 0 0 0 0 0 0 0 0 0 0 0 0
              0 0 0 0 0 0 0).
    - unfold A_irStmt.airA_geo, amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      repeat split; lia.
    - unfold A_irStmt.airA_fp. pose proof FP1 as (FA1 & FA2 & FA3 & FA4).
      pose proof STA as (_ & _ & _ & _ & _ & _ & FA5 & FA6 & _).
      refine (conj FA1 (conj _ (conj FA3 (conj FA4 (conj FA5 FA6))))).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FA2| |];
        unfold B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia.
    - exact ST3.
    - exact MI3.
    - exact RT3.
    - exact WSR1.
    - unfold A_ir2Stmt.air2A_cells. split.
      { unfold stk_shz0, B_i1Stmt.I1_BELOW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZH3 |- *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (spZ - 80 - (144 + 4096)) (144 + 4096));
          [lia| lia| lia| lia| lia| exact SZH3]. }
      unfold A_irStmt.airA_cells.
      split; [exact Z16_2_3|].
      split; [gl Z40_2_3; gl W48; gl W56; gl W64; gl W72; gl W80; at_addr Z88_2_3|].
      split; [at_addr Z96_2_3|].
      split; [exact SHZ3|].
      split; [exact AW3|].
      split.
      { unfold A_irkStmt.airk_state0.
        split; [gl F0; gl F8; gl F12c; at_addr F16c|].
        split; [gl H24; gl H28; at_addr H32|].
        split; [at_addr F24c|].
        split; [gl G96; at_addr G104|].
        split; [gl G120; at_addr G128|].
        split; [at_addr F72c| gl H7160; at_addr H7164]. }
      split; [at_addr F20c|].
      split; [gl F64c; gl F68c; gl G72; gl G76; at_addr G80|].
      split; [at_addr G88| exact SHS3].
    - unfold A_irStmt.airA_vals. repeat split; lia.
    - reflexivity.
    - change DEF_WBITS with 15; lia.
    - lia.
    - intros _; lia.
    - exact OK.
    - left. reflexivity.
    - intros m4 t0y t1y t2y b1 b2 b3 b4 b5 b6 b7 t3y t4y t5y t6y MU4 WM4 MI4 RT4 ST4 SZ4 C1.
      cbv beta.
                                                                                    
      destruct (ZcIInitKitAC.iiz_stk4A spZ lo pv A m2 m3 m4 ltac:(lia) ltac:(lia) ltac:(lia) SP16 PVR
                  ltac:(unfold amem_rng, HIGHMEM_LO, SHB; lia) SZ02 MU3 SZH3 MU4 SZ4) as (STK3 & STK4).
                                                                                         
      unfold B_i1Stmt.bi1_frame in FRM3. tr4 FRM3 m4 MU4 WM4.
      assert (UIR : ret_pc (wz B_i1Stmt.A_I1_RA_R2) = wz B_i1Stmt.A_I1_RA_R2)
        by (apply ret_pc_even; unfold B_i1Stmt.A_I1_RA_R2; lia).
      rewrite UIR.
      eapply (B_i1F.bi1_r2_ok RNG1 FR fc spZ lo pv _ m4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8);
        [exact GEO| exact FP1| exact ST4| exact MI4| exact FRM3_4|].
      intros STF.
                              
      unfold ZcHkStmtIA.iiz_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m4, [(bk, (p, 7176))], [(p, A, 7176)].
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split.
      { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB. subst d1. cbn [d_alloc_n sd_alloc_n].
        rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
      split; [cbn [map fst]; constructor; [intros []| constructor]|].
      split; [cbn; repeat split|].
      split.
      {                                                                                            
        assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m3).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
          clear_nonarith_but INB.
          do 5 (try (apply Forall_cons; [cbn [fst snd]; crange b INB p A|])).
          repeat (apply Forall_cons; [cbn [fst snd]; crange b INB p A|]). apply Forall_nil. }
        assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                        ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A 7176]
                         ++ map to_ablock (LB ++ LBL) ++ FK) m4).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
          clear_nonarith_but INB.
          do 5 (try (apply Forall_cons; [cbn [fst snd]; crange b INB p A|])).
          repeat (apply Forall_cons; [cbn [fst snd]; crange b INB p A|]). apply Forall_nil. }
        refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
        rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
      split; [exact PSO|].
      split.
      { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia.
        - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK. rewrite ?Z.shiftr_div_pow2 by lia.
          clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia. }
      split; [exact MI4|]. split; [exact RT4|].
      split.
      { destruct ERR2 as (errv2 & ERR2). exists errv2.
        eapply rw_cells_transport; [eapply rw_cells_transport; [exact ERR2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
        - cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          unfold RERRNO_A, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
          rewrite !Z.shiftr_div_pow2 by lia. clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia.
        - cbn [disjoint_from fst snd cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          unfold RERRNO_A, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
          rewrite !Z.shiftr_div_pow2 by lia. clear_nonarith; repeat split; try exact I; Z.div_mod_to_equations; lia. }
      split; [exact STF|].
      split; [unfold ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A; exact STK4|].
      split; [exact (ZcIInitKitAC.iiz_keep4A AI L RNG s LB LBL FK m m2 m3 m4 spZ lo pv A HP LOH ltac:(lia) ltac:(lia)
                       SP16 LOA PVR ltac:(unfold amem_rng, HIGHMEM_LO, SHB; lia) SZ0 STK4 MU3 WM3 MU4 WM4 NEWX KEEP2)|].
      split; [exact (wr_at_transport psegs m3 m4 pv 112 (wr_at_transport psegs m2 m3 pv 112 WRP2 WM3) WM4)|].
      split; [cbv [zr_rc zret0 Z_OK]; lia|].
      cbn [zr_rc zr_strm zret0].
      split; [exact FPLE1|].                                                 
      split; [reflexivity|].
      split.
      { cbn [map fst]. unfold LibRepA.inf_blksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk.
        cbn [LibRepA.oblkA app]. apply Permutation_refl. }
      split; [exact (ZcIInitKitAC.iiz_srep4A d LBL HA m2 m3 m4 spZ pv A p bk gr nin j1 j2 ltac:(lia) A16
                       ltac:(unfold amem_rng, HIGHMEM_LO, SHB; lia) ltac:(lia) ltac:(lia) ltac:(lia)
                       PVI PVR PV0 PV8 APV ltac:(lia) ltac:(lia) ltac:(lia) WRA WRP2 WM3 WM4 SCf MU4 Z0_2_3 Z8_2_3 Z24_2_3 Z32_2_3 Z104_2_3
                       C1)|].
      split; [apply A_i2ModelA.init_st2A_head| apply car_init2A; exact OKB].
  Qed.
End ZcIInitA.
