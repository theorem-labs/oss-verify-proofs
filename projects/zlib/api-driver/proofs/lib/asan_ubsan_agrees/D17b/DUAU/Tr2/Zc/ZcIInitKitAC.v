                                                                                                                   
                                                                                                                                                                                                                     
                                                                                                                   
                        
                                                                                                                    
                                                                                                                 
                                                                                                                  
                                                                                                                  
                                                                                                                   
                                                                                      
                                                                                                                  
                                                                                                                    
                                                                                     
                                                                                    
                                                                                                                
                                                                                                                     
           
                                                                                                                      
                                                                                                                       
                                                                                                                
                                                                                                                
                                                                                                                     
                                                                                                
                                                                                                                      
                                                                                                              
                                                                                                                
                                                                                                                
                                                                                                                  
                                                                      
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateCarDef InflateCarrier InflateIeqApi.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_iinitStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require B_i1Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

                                                                          
Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
                                                                                
Local Ltac tr4 X m' MU WM := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ?sg _ ?a ?cs =>
  let Y := fresh X "_4" in
  assert (Y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells sg m' a cs)
    by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.rw_cells_transport; [exact X| exact MU| exact WM|
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
          rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia]) end.
                                            
Local Ltac outK := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside fst snd]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK;
             rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

                                                                                             
Local Ltac ung H F a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.unglueA in H; destruct H as [F H]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.

                                                                   
                                                                       
Local Ltac unconsC H C a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_initRepA.rw_cells_cons2A in H; destruct H as (C & H); cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat Pos.of_succ_nat Pos.succ] in H;
  match type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?x _ => first [constr_eq x a | replace x with a in H by lia] end.
                                                    
Local Ltac w8C C := let H := fresh in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.rw_cells_C8_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs _ _ _ C) as H;
                    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in H by lia; exact H.
Local Ltac w4C C v := let H := fresh in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.rw_cells_C4_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs _ _ _ C) as H;
                      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in H by lia; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_initRepA.cell_eqm32A _ _ _ v H); reflexivity.
                                                                                     
Local Ltac w4nC C v := let H := fresh in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.rw_cells_C4_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs _ _ _ C) as H;
                       apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_initRepA.cell_eqm32A _ _ _ v H); reflexivity.
                                                                                                   
Local Ltac jzC JZ AG o n := apply (JZ o n); [reflexivity| lia| lia| lia| lia| lia
                                             | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply AG; lia].

                                                                                                                     
                                                                                                             
                                                                                                                     
                                                 
Lemma init_rep2zA : forall (mb m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) S pv b (g : Z -> Z) (iwr iw : Z),
  0 <= iwr < 2^31 -> 0 <= iw < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mb S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_zstate pv) ->
  (forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160 \/ S + 168 <= x < S + 7160
             \/ S + 7168 <= x < S + 7176 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) ->
  0 <= S -> S + 7176 <= 2^64 -> 0 <= pv < 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irkStmt.airk_state1 m' pv S iwr ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 20) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 iwr)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 iw); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 iw); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0);
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 0)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 0)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.DISTFIX_A m' S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP pv 0)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A g b iwr iw) 0)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A g b iwr iw)))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A g b iwr iw).
Proof.
  intros mb m' S pv b g iwr iw IWRR IWR B AG S0 SH PVR K1 C20 K64 W88.
                                                                                    
  assert (JZ : forall (o n f : Z) (w : nat),
            cell_at (A_i2Stmt.ai2_zstate pv) (Z.to_nat o)
              = Some (CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))) ->
            0 <= o -> 0 <= n -> o <= f -> f + Z.of_nat w <= o + n -> o + n <= 7176 ->
            (forall x, S + f <= x < S + f + Z.of_nat w -> m' (wa x) = mb (wa x)) ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell psegs m' (S + f) w 0).
  { intros o n f w C O0 N0 F0 F1 F2 Ag.
    eapply A_initRepA.cell_agreeA; [| exact Ag| lia| lia].
    replace (S + f) with (S + Z.of_nat (Z.to_nat o + Z.to_nat (f - o))) by lia.
    eapply (A_initRepA.zpiece_cellA mb S _ (Z.to_nat o) (Z.to_nat n) (Z.to_nat (f - o)) w B C); [lia| exact S0| lia]. }
                                     
  destruct K1 as (K0 & K24 & K48 & K96 & K120 & K160 & K7160).
  unconsC K0 c0 (S + 8). unconsC K0 c8 (S + 12). unconsC K0 c12 (S + 16).
  unconsC K24 c24 (S + 28). unconsC K24 c28 (S + 32).
  unconsC K48 c48 (S + 56).
  unconsC K96 c96 (S + 104).
  unconsC K120 c120 (S + 128).
  unconsC K7160 c7160 (S + 7164).
  unconsC K64 c64 (S + 68). unconsC K64 c68 (S + 72). unconsC K64 c72 (S + 76). unconsC K64 c76 (S + 80).
  rewrite !A_initRepA.init_st2A_eq.
  split; [|split; [|split; [|split]]].
  -                                                                                                             
                                                                                                                   
                                                                           
    unfold A_initRepA.ist2A. cbn.
    split; [rewrite Z.add_0_r; w8C c0|].
    split; [w4C c8 HEAD|]. split; [w4C c12 0|]. split; [w4C K0 iwr|]. split; [w4C c24 0|].
    split; [w4nC c28 (-1)|]. split; [w4C K24 32768|].
    split; [jzC JZ AG 24 40|].
    split; [w8C c48|]. split; [w8C K48|]. split; [w4C c68 iw|]. split; [w4C c72 0|].
    split; [w4C c76 0|]. split; [w4C K64 0|]. split; [w8C W88|]. split; [w8C c96|]. split; [w4C K96 0|].
    split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8C c120|]. split; [rewrite Z.mul_0_r, Z.add_0_r; w8C K120|].
    split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|].
    split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|]. split; [jzC JZ AG 72 96|].
    split; [rewrite Z.mul_0_r, Z.add_0_r; w8C K160|].
    split; [w4C c7160 1|]. split; [w4nC K7160 (-1)|].
    split; [jzC JZ AG 7160 16|].
    split; [w4C C20 iwr|]. split; [w4C c64 iw| exact I].
  -                                     
    intros i Hi. unfold A_initRepA.ist2A; cbn [is_lens]. rewrite A_initRepA.arr16_zeroA.
    replace (S + 168 + 2 * i) with (S + (168 + 2 * i)) by lia. jzC JZ AG 168 640.
  - intros i Hi. unfold A_initRepA.ist2A; cbn [is_work]. rewrite A_initRepA.arr16_zeroA.
    replace (S + 808 + 2 * i) with (S + (808 + 2 * i)) by lia. jzC JZ AG 808 576.
  - intros i Hi. unfold A_initRepA.ist2A; cbn [is_codes]. rewrite A_initRepA.arr32_zeroA.
    replace (S + 1384 + 4 * i) with (S + (1384 + 4 * i)) by lia.
    destruct (Z_lt_le_dec i 722) as [HL|HG]; [jzC JZ AG 1384 2888| jzC JZ AG 4272 2888].
  -                                                         
    unfold ZiRepA.isk_rangesA, A_initRepA.ist2A.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_wbits is_wsize is_whave is_wnext
         is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen
         is_ndist is_have is_next is_sane is_back is_was is_lens is_work is_codes is_window].
    unfold HEAD, SYNC.
    repeat match goal with |- _ /\ _ => split end; try
      first [ lia
            | intros i Hi; first [rewrite A_initRepA.arr16_zeroA| rewrite A_initRepA.arr32_zeroA]; lia
            | intros i Hi; cbn in Hi; lia
            | cbn; lia ].
Qed.

                                                                                                               
                                                                                                                 
                                                                                                                
                                                                                                                   
                    
Definition zaSW (sp pv S : Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  [(sp - 80 - AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80 - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80)); (pv + 56, pv + 64); (S, S + 7176)].
Definition irW (sp pv S : Z) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl :=
  [(sp - 80 - 144 - AM_STK, sp - 80); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80 - 144 - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80 - 144));
   (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 24); (S + 24, S + 36);
   (S + 48, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
   (S + 7160, S + 7168)].

                                                                                                                 
Lemma iiz_stk4A : forall (spZ lo pv S : Z) (m2 m3 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem),
  17594333495296 <= lo -> lo + 8432 <= spZ -> spZ <= 2 ^ 47 -> spZ mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 spZ 8192 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (zaSW spZ pv S) m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (spZ - 80) (144 + AM_STK) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (irW spZ pv S) m3 m4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (spZ - 80 - 144) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 spZ 8192 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 spZ 8192.
Proof.
  intros spZ lo pv S m2 m3 m4 LOH LOS SP47 SP16 PVR SAR SZ2 MU3 SZ3 MU4 SZ4.
  unfold zaSW, irW in *.
  pose proof PVR as PVR'. pose proof SAR as SAR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR', SAR'.
  assert (S3 : stk_shz0 psegs m3 spZ 8192).
  { eapply (A_i2wKeepA.stk_shz0_patchA _ m2 m3 spZ 8192 80 (144 + AM_STK) SZ2 MU3 SZ3);
      try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; Z.div_mod_to_equations; lia).
    intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hx. outK. }
  split; [exact S3|].
  replace (spZ - 80 - 144) with (spZ - 224) in SZ4 by lia.
  eapply (A_i2wKeepA.stk_shz0_patchA _ m3 m4 spZ 8192 224 AM_STK S3 MU4 SZ4);
    try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; Z.div_mod_to_equations; lia).
  intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hx. outK.
Qed.

                                                                                                                   
                                                                                                          
Lemma iiz_srep4A : forall (d : DS) (LBL : list ablk3) HA (m2 m3 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (spZ pv S : Z) (p : aptrA) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk)
    (gr : Z -> Z) (nin : word) (j1 j2 : list byte),
  0 < S -> S mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S -> S + 7176 <= 2 ^ 47 ->
  (S + 7176 <= spZ - 4320 \/ spZ - 80 <= S) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> 0 < pv -> pv mod 8 = 0 -> (pv + 112 <= S \/ S + 7176 <= pv) ->
  pv + 112 <= spZ - 4320 -> 17594333495296 <= spZ - 4320 -> spZ <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 m4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2Stmt.ai2_zstate pv) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (irW spZ pv S) m3 m4 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nin] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (pv + 8) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (pv + 24) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 j1 12))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (pv + 32) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv4 j1 20))] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 (pv + 104) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 j2 16))] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.airA_cells1 m4 pv S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcalloc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 j2 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_wrap OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS) 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC)
    m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA ([(b, (p, 7176))] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) ([(p, S, 7176)] ++ LBL)) HA pv
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zret0 {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_in := 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out := 0;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_wrap OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS =? 0 then 0 else Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_wrap OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS) 1;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_data_type := 0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_msg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL |} OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2ModelA.init_st2A gr b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_wrap OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ir2Stmt.ir2_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DEF_WBITS)).
Proof.
  intros d LBL HA m2 m3 m4 spZ pv S p b gr nin j1 j2 SA0 S16 SAR SAI S47 SAP PVI PVR PV0 PV8 SAV PVL SPL SPH
    WRA WRP WM3 WM4 SCf MU4 Z0 Z8 Z24 Z32 Z104 C1.
  unfold irW in MU4. cbn [zr_rc zr_strm zret0].
  destruct C1 as (TI4 & TO4 & AD4 & SP4 & AS4 & RQ4 & W644 & W884 & SS4).
  assert (OK : A_ir2Stmt.ir2_ok DEF_WBITS) by (apply A_i2ModelA.ir2_okb_iff; vm_compute; reflexivity).
  pose proof (ir2_ok_rangesA DEF_WBITS OK) as (WRR & WR).
  pose proof PVR as PVR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR'. pose proof SAR as SAR'.
  unfold amem_rng, HIGHMEM_LO, SHB in SAR'.
  assert (AG : forall x, S + 36 <= x < S + 48 \/ S + 108 <= x < S + 120 \/ S + 136 <= x < S + 160
                         \/ S + 168 <= x < S + 7160 \/ S + 7168 <= x < S + 7176 -> m4 (Mem.wa x) = m3 (Mem.wa x)).
  { intros x Hx. assert (X0 : 0 <= x < 2^64) by lia. apply (munch_keepA _ _ _ _ MU4 X0); outK. }
  destruct (init_rep2zA m3 m4 S pv b gr (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)
              ltac:(lia) ltac:(lia) SCf AG ltac:(lia) ltac:(lia) ltac:(lia) AS4 RQ4 W644 W884)
    as (IS1 & IS2 & IS3 & IS4 & IS5).
  unfold ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
  exists (A_i2ModelA.init_st2A gr b (A_ir2Stmt.ir2_wrap DEF_WBITS) (A_ir2Stmt.ir2_bits DEF_WBITS)).
  split; [apply A_i2ModelA.seqr_init2A; lia|].
  exists S, 0, 0. unfold ZiRepA.srep_infA_at_hz.
  unfold ZcHkStmtA.HKA_ZC. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr].
  split.
  {                                                                                                               
                                                                        
    ung TO4 T40 (pv + 56). ung TO4 T56 (pv + 64). ung TO4 T64 (pv + 72). ung TO4 T72 (pv + 80).
    ung TO4 T80 (pv + 88).
    destruct (z16_cellsA m4 (pv + 40) T40) as [T40' T48].
    tr4 Z0 m4 MU4 WM4. tr4 Z8 m4 MU4 WM4. tr4 Z24 m4 MU4 WM4. tr4 Z32 m4 MU4 WM4. tr4 Z104 m4 MU4 WM4.
    assert (LA : 0 <= Z.land (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 <= 1)
      by (pose proof (Z.land_ones (A_ir2Stmt.ir2_wrap DEF_WBITS) 1 ltac:(lia)) as E; change (Z.ones 1) with 1 in E;
          rewrite E; pose proof (Z.mod_pos_bound (A_ir2Stmt.ir2_wrap DEF_WBITS) (2^1) ltac:(lia)); lia).
    unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_data_type zs_adler zs_msg].
    split; [at_addr T56|]. split; [at_addr T64|]. split; [at_addr T72|]. split; [at_addr T80|].
    split; [at_addr TI4|]. split; [at_addr T40'|]. split; [at_addr TO4|]. split; [at_addr AD4|].
    split; [exists 0; split; [unfold ZiRepA.zmsg_infA; left; split; reflexivity| at_addr T48]|].
    split; [exists nin, (Z_to_bv 64 0), (Z_to_bv 64 (bv8 j1 12)), (Z_to_bv 64 (bv4 j1 20)), (Z_to_bv 64 (bv8 j2 16));
            split; [at_addr Z0_4| split; [at_addr Z8_4| split; [at_addr Z24_4| split; [at_addr Z32_4| at_addr Z104_4]]]]|].
    destruct (A_ir2Stmt.ir2_wrap DEF_WBITS =? 0); repeat split; lia. }
  split; [rewrite A_i2ModelA.init_st2A_head; exact eq_refl|].
  split; [exact IS1|]. split; [exact IS2|]. split; [exact IS3|]. split; [exact IS4|].
  split; [intros H0; exfalso; apply H0; reflexivity|].
  split; [exact IS5|].
  split.
  { unfold ZiRepA.isk_blocksA. rewrite A_i2ModelA.init_st2A_self, A_i2ModelA.init_st2A_wblk. split; [| reflexivity].
    unfold ZRepA.grant_atA. exists (p, S, 7176).
    split; [cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
    cbn [fst snd]. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE]. lia. }
  split.
  { unfold ZiRepA.isk_wrA. cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [| split; [intros H0; exfalso; apply H0; reflexivity|]].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRA| exact WM3]| exact WM4].
    - eapply wr_at_transport; [eapply wr_at_transport; [exact WRP| exact WM3]| exact WM4]. }
  split; [unfold ZiRepA.isk_apartA; cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE];
          split; [lia| intros H0; exfalso; apply H0; reflexivity]|].
  split.
  { unfold ZiRepA.isk_invA. rewrite A_i2ModelA.init_st2A_wblk, A_i2ModelA.init_st2A_wsize.
    cbv [ZiRepA.IS_SIZE_A ISLayout.isl_SIZE].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold amem_rng, HIGHMEM_LO, SHB; lia|].
    split; [lia|]. split; [exact PVR|]. split; [split; intros _; reflexivity|].
    split; [intros H0; exfalso; apply H0; reflexivity|]. split; [left; reflexivity|].
    split; intros H0; exfalso; apply H0; reflexivity. }
  unfold ZiRepA.isk_shA. split; [exact SP4| split; [exact SS4| intros H0; exfalso; apply H0; reflexivity]].
Qed.

Section ZcIInitKitC.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

                                                                                                               
                                    
  Lemma iiz_keep4A : forall L RNG s LB LBL FK (m m2 m3 m4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (spZ lo pv S : Z),
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m ->
    17594333495296 <= lo -> lo + 8432 <= spZ -> spZ <= 2 ^ 47 -> spZ mod 16 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m spZ 8192 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 spZ 8192 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (zaSW spZ pv S) m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 m3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (irW spZ pv S) m3 m4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m3 m4 ->
    (forall a, S <= a < S + 7176 ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.iizX pv a -> m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) spZ a ->
      ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.iizX pv a -> m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Proof.
    intros L RNG s LB LBL FK m m2 m3 m4 spZ lo pv S HP LOH LOS SP47 SP16 LOA PVR SAR SZ0 SZ4 MU3 WM3 MU4 WM4 NEWX KEEP2
      a Ha HC NX.
    unfold zaSW, irW in MU3, MU4. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof PVR as PVR'. pose proof SAR as SAR'. unfold amem_rng, HIGHMEM_LO, SHB in PVR', SAR'.
    destruct (KEEP2 a Ha HC NX) as [E2 W2].
    split; [| intros X; apply WM4, WM3, W2, X].
    pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
    assert (NA : ~ (S <= a < S + 7176)) by (intros R; exact (NEWX a R HC)).
    assert (NP : ~ (pv + 12 <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    unfold stk_shz0 in SZ0, SZ4.
    destruct (Z_le_gt_dec (shadow_of (spZ - 8192)) a) as [L1|L1];
      [destruct (Z_lt_ge_dec a (shadow_of spZ)) as [L2|L2]|].
    - assert (AI0 : AddrAU.img_hi <= a < 2^64)
        by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by lia; Z.div_mod_to_equations; lia).
      rewrite (shz0_byteA m4 _ _ a SZ4), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia;
        unfold shadow_of, SHB in L1, L2 |- *;
        repeat rewrite Z.shiftr_div_pow2 in L1 by lia; repeat rewrite Z.shiftr_div_pow2 in L2 by lia;
        repeat rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia.
    - unfold shadow_of, SHB in L1, L2. rewrite Z.shiftr_div_pow2 in L1 by lia. rewrite Z.shiftr_div_pow2 in L2 by lia.
      transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
      transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
    - unfold shadow_of, SHB in L1. rewrite Z.shiftr_div_pow2 in L1 by lia.
      transitivity (m3 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU4 Ha); outK|].
      transitivity (m2 (Mem.wa a)); [apply (munch_keepA _ _ _ _ MU3 Ha); outK| exact E2].
  Qed.
End ZcIInitKitC.
