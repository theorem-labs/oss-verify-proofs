                                                                                                                   
                                                                                                                                                                                                                     
                                                                                                                   
                        
                                                                                                                    
                                                                                                                 
                                                                                                                  
                                                                                                                  
                                                                                                                   
                                                                                      
                                                                                                                  
                                                                                                                    
                                                                                     
                                                                                    
                                                                                                                
                                                                                                                     
           
                                                                                                                      
                                                                                                                       
                                                                                                                
                                                                                                                
                                                                                                                     
                                                                                                
                                                                                                                      
                                                                                                              
                                                                                                                
                                                                                                                
                                                                                                                  
                                                                      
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZcIInitKitAC () := KReplay.lz_vm "##q:I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00C9!t'[LibA5ExecF9footprintI!st[3DUA6ModelA7PStateA00I47Corelib4Init9Datatypes4list!sF?prod!uR_Spec8AsanCtrl4aptr!t:,7Numbers7BinNums1Z00!wiv6ablock00I45stdpp9bitvector;definitions2bv00K!tk=N02!sD=8positive!sKI3!w7<6option00C!v#o=AMalloc_iface5AHEAPC!yxf5psa_mC!uC;3app!sC,5Lists7ListDef3mapC;!uZh8ArmStmtA9to_!x[%C56Stdlib6ZArith6BinInt1Z2le!xR>Z!x,I1!t,<3add!sC=pow!xg25Logic2eq00!s]<6modulo!u,@1!x<]Lib8RunConst4ATOP!w\j7LayoutA8amem_rng!s~j6StackA8stk_shz0C:!s}d6DAUImg5psegs!vh`5Frame5munch!}xj2Zc<ZcIInitKitAC4zaSW!tsgwmono!tsz3irW!{Q83and!{R>2ltC!s]8not!#5h}<aclient_addr!t6~3aci!w8m:ZcHkStmtIA4iizX!y'`3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewK!#:tB2!#4Uh7ATOP_lo!stohiK!zn<1!wzli9A_i2wKitA>!z2'splitA!#8g8or!#?z-!s@2!tetStmt<ZSTRM_SIZE_A!zjyzcXAC4!~`1:!s,%_dec;Z_le_gt_dec!#:&jShadowA9s!s-$_of!#=;<sub!wR26Specif7sumbool!#4m>gt!uOBt_ge!uO$!si=e!#5X76eq_in!#?C<6shiftr!uN=div!sC<?!sc%_div_pow2!~#<!#JN$1I!u['9micromega:ZM!s1';!t+%!wu$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Lt<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#FC:1!va=!|H%K!sFA1!tZA=!tZ0C!yQ<4f!|8?7div_mo!#Hv=mul!sC<=mod_pos_bou!t3>!sM$neg!sM25!tu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!w%<:comparison!#4Q=7!sL%e!#<&[6Common7RunDraw:atop_range!tB<>pow!vR$nonneg!#;174True!u->:pow!sf&!#4LA2K!#4LL3!|tD5Psatz06!sOK4!~9>3Pol01!#O/?!t_L!#7J<3nat!sEC1!vBN2!taK5!sOK7!tLN1!#96?3!sD@2!#96E8!sJF5!#7UD!t9G3!sJF7!vbD3Op2!#97F3!sIE5!t;I!uuF7!sIE4!~U85False00!#A&78!#A&$_r!#JwC1C!#`j?7Z_to_bv!#I>v:shz0_byteA!xNF6!#CG<of_nat!#Fpq4nshz!umkSp7A_minvA8nshz_val!#<s59SatDivModCZ_mod!#7\%!#7c8!#8K-!#][`9LiaTuning9zify_done!yl<trans!x|w;munch_keepA!#:F<pro!#Pdl3D6A8Callee6a6AM_STK!~7I4!#\5e7outside!t@I6".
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
    ltac2:(KReplay.run1z (kr_t_ZcIInitKitAC ()) [] "#/=]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g001Mg002[g003iS10g004IS11Q11g004ig0065S12O2Q12O2S13O1S14Q14Q!sS$6SS15O1g007oS16g008RS17g0090S18Q!s%1g009US19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?!sw$::Q16Q17Q!sJ%@O1S1AO1S1BpB1000S1CQ!s%,2!s%+g00:\p,2rcp,2AIf=f<g00<=S1Df;!t$$=GS1EQ15g00=dS1FQ13!s4%>@S1GQ1EQ13f:f9O3O4f8O3f7O7g00?ZS1Hg00@6S1IQ!uS4!s%>g00@TS1JQ!s%Q!ss8>O1!s$,S1KO1S1L!s:/!s$WS1Mf3O2Q!uV$A9S1Nf4Q!u[3!ti/=!sj7OO2f5!sl$f6g00AVS1P!sl'!xb&Q!s6$!u[2!sB&RO1S1SO1S1TO1S1UO1S1VO2S1WO2g00B3S1X!xN%BMS1Yf7!sr$!yR$Z!sH%mS1[O3Q1HQ1Ng00CKS1!xx%O1!sR$!vK$]O2f7!sV$DVS1^!sm&!u_5!td&_O1S1`!s2%aO1S1bO1S1cO2Q!sb5!wz+b!sV%d!v</e!tB$EnS1fg00GES1gf?f;!sh$LO1S1hO4Q1fQ1gf=f<Q1hO4g00HUS1ig00I^f=f;f:O3f@f?O3g00K:S1jQ1gfAf@O3Q!sM$LCf?f=f<O3!s<'!sH$BfAO3!vZ%M^S1kQ1Hf?f0!t`$N9S1lf0Q1Nf?Q1eO2S1mO2!sA%US1ng00NnS1o!vg$g00PV!|k,O2S1p!|?$5Q!|V'Q!|Q+JfI!|Q$HO3fCf1O5O1!}q%i201apB1120!}j$k!wy$[f0O2S1qQ!t]%PQ!yD&!~r$rO2S1sO2O2S1tQ!t\&Q!tK>KfJ!tK$IO3fDf1O5Q!uA$R5S1ufCf2O2O1!tH$XQ1BfIg00SOS1vf3O1O1fJQ!s1'O3Q1n!sL%g00TSS1wQ1g!sG,3g00UPS1xQ!#4L$yO3O1!sY+Q!sT-4!ss%!sG$!u~%O2!s-%!s+2!v5'!u^HLfK!u^$JO3fE!u^&Q1ufD!uY%g00V2!{j+HQ!#4hQ!s%=!#4c=J!s%F!|e$zO1!s$7S1{!s?9!s$OS1|Q!~\+O2S1}g00W@!v%/!~z08!s%g!ug>{O1S1~!u-E!s$B2S20f?Q1^fGQ1cO2!s2+eO2f8f7f6f5f4O4!{A,NQ1vf7O1O1fO!s1+!{<-!za&!sB+!za'!sG88!{&6!t9,!sI+1fP!s1+!t95P!sp3!sG89!t94!uJ29!t7$Q!s1+!t75Q!sn3!uJ8:!uJ6f0!t8&Q!sH'1fR!s1+!t85SQ1vf;!t8>!sG$<!t84g00XNS21!t</<!t<$T!s1+!t<5T!ss3S22!sJ3!t|$=!t?8i!#AT,ZfYQ1DfXO1!#3h;WfVO3O4fUO3fTfPf<fLf:O;g00ZLS23Q1HfPf<O2Q1lf<!}&/!y1&HfNf=!sE%=Q1NfN!zk$O2O2S24f@f>f0f<O3i211RpB012!v[$24O1S25eQ25!#8o&NfP!}a-!#=9'26O1S27O1S28O2f>!t9%>!sV&c!t9'9f<g00Zf!st,QQ!sW$?!sW%?!s9$g00[@!sY%g00\af?O1f0O3O1i221X!tn$!w2$29O1S2:eQ2:g00^;g00^bS2;g00`;S2<fSQ1hO2O1S2=f?!st$`XS2>Q1HQ!s8+a8S2?!s5&O2Q!sD&;Q2<fT!se+@f@O2Q2?Q!s0&!yA%VQ1vfA!yA$Y!s1+O3f0!si,U!si+AfA!t>%TfBQ2;fVO1!t=&l!s7-g00b;S2B!s9-!sL+CQ2;fW!s]%B!s4/!t\%!tQ$D!t\$\!s1+!t\%lfDQ2;fX!t0'WS2C!#?q$c3S2DQ2<fY!tw$S2E!#DL&!xG&FO!#IJ$!wt$0!#7MT!#6mCS2GO2S2HfFO2i231z!xN$3f3g00cSS2IQ2E!#?p%2FO2S2JO2S2Kg00d0S2LQ2EQ2Fg00dYS2Mg00e9S2NO1Q10Q2NO1g00eeS2OQ1!#<x$fCS2P!s3+aS2Qg00gES2R!s;'h0S2Sg00hOS2TQ2Tg00hoS2Ug00iOS2V!vW%j:S2W!v8$[O2S2Xg00j]S2YQ!s<%2FO2O4g00kDS2ZO7g00kdQ!t3&Q2UO2S2[g00lFf0f2g00m8S2\g00mRS2]g00n2S2^!xJ%!s6%Rf0f!xz$^O3dg00o>!tL%f1O3O4S2_i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!#Cv$!vr&`f0i277__arith!sG$7S2aO3O6S2b!xl%Q2KQ2GO2fEO2S2cg00o]S2dQ2<fZ!yS&eQ2JO!#5]'2Q2JQ1[O3S2fO1S2g!s<'<f[!sW&hQ1Ng010>S2iQ2JQ2IQ2h!sk$S2jO2Q1Y!s6'O2O3!#6=&10[S2k!s@'Q1l!u?$!s[$l!#FH'!sb$<f\!t8&m!sG&n!sW%2n!s|&!sz+1BS2oQ!sN&!sI$J!xJ&p!sz$!s7%!sz$]!sz&q!sz&rO!|/$2r!sW$!sz/iS2sQ!sN&Q2f!uw'IQ2<f^!sl&t!t@&[!uW-2OS2uQ!sA'!s_+!tM%_!s_&v!tM&wQ2v!sb'!t&$!s?%!sW,`!sW&x!s>+2dfaQ1Z!wr/1Z!wr&yO1S2z!s<%fb!xg$iQ1ZQ2Ifb!sZ$S2{!wa$!s5+|!wc,Q2k!s=&!w]&!sH%}!w]/fc!s<&~!w/&~!s6$!vV'Q2o!sH&!si$!te$2S3!#?a$!s7%Yfd!si%31!wA%31!wA0Q2s!sH&Q2y!w;+fe!s|&!w0+Q2u!s;'!sN+1Yff!t'&2ff!vv-!s=&!sJ&g!s3'f5Q2\g0135S33g013[S34!up'O2Q2}eS35O1S36!u8$!#Mr&!sD$S37f=Q2\Q33Q!s\%!zT%Q2leS38O1S39!#NZ+8!v1$f8!xf%3:O2S3;g014<S3<!#Go'kQ1}Q20O2S3=g015OS3>!#6<'3?!w^'QO2S3@Q2`Q2l!uZ%S3A!s/'B!ws'!sL$Cg0167S3Dg016SS3E!su%f1O3pB0000i282HapB0128S3FQ3CQ3D!#3g&J!#My,!sF$GQ!t_%1VO2S3HQ3@!t<'V!yM,W!s\'S3I!s/'J!t#&!tO%1V!tO,!tI'K!tI01WO2S3L!tL1M!tL'rO2S3N!tL-r!tL,s!tL,O!s/'P!tL1r!tL5Q!tL1sO2S3R!tL1Sf1!x]01Q!x]$3@eS3TO1S3UQ3Of4Q!s3%VQ3If7!s3&WQ3Ap-0!s%%Q!#_T,!s%/g0177S3XQ2Ng017WS3Yg018CS3Z!sD%8lS3[!s1%9U!s-%:6!#>+$2S3\g01:TS3]!s@%;=S3^Q!s%7g01;\S3_O1O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO2S3gO3Q!tR$Q!t'$Q3eO2S3h!s:1dO2S3iQ!to$Q3\!s='`O2S3jO3S3kO3O3O3g01<;S3lQ!uL'<gS3m!s1%=PS3n!v'$I!#c=$3oO2S3p!ss'_O2S3qO3S3r!tK1!uP%fO1S3sO1S3tO2S3u!sJ1!xA$v!s:'m!s+$pQ3iO3S3w!sQ1bO2S3x!s:1aO2S3y!s:'j!sh-!tQ+_!wO%zO3S3{!ud%!s$'g01>9S3|!#3#$MQ2N!#Jy$!#@w&1>eS3}!so$!s+,g01?CS3~Q12f6O2f4Q!#AB%O4S40f!sR+!sG$7O2S41f8!sJ,O4f1!sI05O2S42f3!s;08O2S43!s^1O4Q!#BG'1?aS44!#A5+SQ2T!s%$Ug01@ES45!sB7Q2Q!s=9VQ12!#BF%1|O2S46Q2Yg01@iS47!s<$RO2S48O4Q2ZO7S49g01ALS4:!sv7f:O6S4;O7Q1xQ2TO1Q!ty9Q!u8<B0S4<!u8\ZO2S4=g01BTS4>Q2X!u,&O6S4?!tb+!sp@!ul&!#I+%2S4@Q4>g01C;S4A!xs%C^S4B!sR$=!sU'SO2S4CO3!s6':O2S4DO3!tN'8!v/D!w}9!w,:;O6S4E!u?H8Q1RO1S4FO2S4Gg01DAS4Hg01DhS4I!vZ-QO2S4JQ17!#Ky+O3S4K!u9'!xBZQ!x=W4KQ!x,3L!x,Hg01EKS4M!sk$@!uQ'hO2S4NO3Q4>Q!x3$Q!x-&K!vD';O2S4OO3S4PQ4G!w~N!u=A!t:%O!#L7&GO2S4QO3S4RQ2Y!tJ'9O2S4S!t@&!y>q<O6S4T!tsBSQ4HQ!xy%4JQ1?!ut+S4U!t_E!uwG8!wO']O2S4VO3S4W!uw-8!|z+X!u|J!tCAD!yS0!u7gX!u7'OO2S4YO3S4Z!u7$@!t34!#6}\!#UeI!#eV$!#et-8Q27O1S4[!#Ut@!s$'S4\O2!u4$!z3+4UO7O8!s$3Q2[Q2_!#Rb$!#RV$!#RM$i294__x1pB0129i2:4__x2!s4$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__x8!s4$@i2A4__p!t>%Ai2B4__p!t>%Bi2C4__p!t>%C!#CZC!#Iw&|f4O2S4]f8O2Q2yg01EnS4^!#Ev%4_!#Nq%4!#Nq'f9!#x\$!#L3'1kf;Q3:!#Pa$!s`,`!#TG+6Q1hO2!sh&2J!sh$:!sh/HQ1Nf9!#U_$4O2Q1kf?Q1lf5Q!#ry$!sH&:Q!#x3&!td&:Q!#xf+f9!zS&af:O!uU'4\f9!#LN$9!sq&!#G`'!s+S129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!#`N$1[fa!uE&[fDO2Q20f>fDfE!#e5+f=fuftfaf:fCf;fJfKf`flfmfoOD!#Y:$i2D7__sat53!s7$Di2E!s7&1!s7$Ei2F!s7%49!s7$Fi2G!s7&8!s7$G!s='H!s_&0!s7$H!se'I!s=&2!s7$I!t5'J2H!sw%Ji2K2H!s[%Ki2L2H!{x%Li2M2r!s>%Mi2N2q!s2%Ni2O2H!tJ%Oi2P2H7!s2$Pi2Q2H6!s2$Q!sh'R2H!|t%Ri2S1r!s1$Si2T1q!s1$Ti2U2H!uq%Ui2V2H!tt%Vi2W2H!ux%W!th'X1!uJ%Xi2Y2L!sC%Y!y3,E!y3%E!y3&g01FKS4bQ1Bg01FiQ1Ag01GKQ1@!#Ua%S4cQ1B!#dK%0f_Q1vfG!#3R$dO3i2Z1o!}7$ZQ!sl$Q!sU-Q4cf0O!}V%ZQ2\!s9%O2f^Q1vfFO1O1g01H1S4ef^Q2eQ1hfFfN!so$!|K%<!#['$!s2$e!|b&I!#9%%Q3oO!#[K$e!s1$!sB/S4f!~P,2;Q2hO1S4gfG!ut%GQ1NQ4gf0O2!|0%0123Q2C!}t$DQ2eQ!#f/,2HfG!sJ'f4!t?&2JO2S4hQ2L!sT%Q!#`t$!}O%Q4h!~8%FO2!s|+f[!s{,lfHQ2HO2S4i!s~&2Q2If!#_d%4jQ2L!sU$!s|+!u%'j!s~$O2!vA&2I!#_P&S4k!ug-HfI!u_%I!vX$H!vj4q!vj<q!vj4!vB1d!#`j'!#bg+q!#5?'!si&!#Yt&r!#]h/!#`P+!#b=1!#`-$S4l!u'$Q4l!sg&!s`'o!#`Q+!#a{,2w!#3^$2w!#]K2!#`I'!#aa/!#`E&!#]M-!s<+!#aR1a!#Dg%!ua&4m!#aO-!s<'!sT+b!sT&n!s>+2d!w0'<fc!sD&o!w:8!#ao'3o!#ao$4pO1S4q!#9B'!sl&d!sl&r!sl2S4s!wD&3o!tk$s!x/+Y!s3,!wL/!s;&!#ZB%3oO2S4t!#fn1!tC&!}%%S4u!tC4v!s_&w!wy&w!t7&!wy,!sI&Q1l!uQ&2S4x!x+&3o!t50f!t5&y!t54z!t5&{!xY%4{!xY4!sI&Q4p!#g<-!t#&g!t#&|!t#4}!tk&!x{0!s<'!sr+!ts/h!sr&~!sr350!s\%50!y;/!s<'!sl2i!sl%51!x{9!yP&fj!sM&!s>&!x}-fk!sA&3!xe053!xe-!s3+!xe/!s;&Q!xZ4fl!sx&4!w3%55!w|%55!xB4!sI&Q!x74fm!sj&6!sj&7!ww%57!ww4!sI&!ww2fn!sg&8!w_7!s<'!w_1f!|`%S59!wG&9!wG09!wG1fp!sT&:!w2-fq!#4z0fr!#4y-fr!#4x&1Y!s2+!vr-!s:&!#4~1fs!#4}$5;!vf&;!#4}2!sH&!#4|/1Yf!#5]%5<!vZ&<!#kS3!#o/22Ifu!#5+5!s;'!#5',f!#5h$f!#oH-f!#oG-fw!#4k,fx!#l<%!#n~&y!v5&!#n~$y!#k[&1Y!s2&S5=!v81!s=%Q!#np1z!sS&!$$g$Q5>!so&!v8,!sH%Q!#ne1{!s^&?!v8&?!v84{!#n=12If|!s[&@!v;2|!sQ21Yf}!sQ&Af}!v>/}!#n[&Q1Yf~!s3+36Q37Q39Q3;fE!#hU/!}9&4teS5B!#m[%HQ1[f@O2S5CQ1lf@!sK&fMQ!sI1HO2S5D!#>Z$!sI&UQ38O1S5E!sL,P!vX$fP!yi&S5FQ!#nr+3=Q3?Q3BQ3FQ3GQ3HQ3JQ3KQ3MQ3NQ3PQ3QQ3SQ3UQ3OQ3VQ3IQ!#j,0!s%5!us$!s%O3XQ2NQ!#gz&!#g;0!s%5tO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO2S5O!sz'!#iN05MO2S5PO3S5Q!#gy3uO3S5R!s=4hO3S5S!s='wQ3j!#gF+Q3|O2S5T!uA&!s/+3Y!tN93^Q5NO1S5UO2S5V!#kg15!xF$W!s:1GO2S5X!so-yO3S5Y!tN'!v[+!#jy35U!#8{$!s<$5V!t_35O!tL+5P!vL:LO2S5ZO3S5[!tc1KO2S5\!s:1JO2S5]!v]35XO3S5^!s='xQ3{O3S5_!#k-0!vj+O2S5`!vl'!s/~!s/'!x$-!#lM'!s$A!#lk&Q!#lf3!#kf/@O2!#kc-f4!s>&<O2S5aO4!#lu1:O2S5bf6!s5&>O2O4S5c!#lz-!sT-9O2S5df5!s5&=!sT%e!#m91;O2S5ff7!s5&?O2!#m;0!#arQ!#^?@6Q2YQ4O!#[p'!#bG8BO6S5g!#gJ\!#kcO26O2S5h!#fL3!#kT'<O2O3S5i!s6'_O2S5j!#kTd!#`T@X!#cY,zO2S5k!vSBCO6S5l!vS]!#j1HQ!vH6KQ4CO3S5mQ5k!v5~!v54`O2S5n!v5BDO6S5o!#n-~!#n-3!#eX$!#F4$p!#n925q!z[JM!w4'NO3S5r!w<35pQ4DO3Q5n!#rv{EO6S5s!#rvGJQ26O1S5tO2S5uQ4HQ5pO!#rIa!vHQ!v:%5r!vN$!#i{,!#Mh%v!#qf45pQ4@O3Q5u!v`|FO6S5w!#44G7O2S5xQ4HQ!#u{e!~&Kr!~&7SO3S5yQ5x!#tgkX!uM$!t5%CQ4QO3S5z!#p_mS!sz&{!~{$!|{'S5|!v^D<!xSO!tYG!#~-':O1S5}O2S5~!#wW&8O2S60O3!tt0!vYM!so+1cO2S61O3S62!yA+O6!uc~!uc4G!u:Z4G!u:'eO2S63O3S64!u:Mg01IPS65!u?O!}Q:GO6S66!u0A64!u]$Q!}F,!#w7]MO2S67!sw$G!#:RAHO6!~\G!u~hIO!u{C2!u{g!up%5~!}R'68!t_;J!usI!}CGOQ4V!|}&8!#3uf5j!#~Jl5h!tf$!$%_'7Q1UO!~2$9!#5pm8Q4Y!ux%5h!s}4!x595|!#4AM{!t7'!$/J&!#?z$vO3!#93+!#~J5!s$9!#~`:pB0129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@i2[4__x!sX%[i2\5__x1!$CS$\i2]!s5$!#~>$]i2^!s5$!#nL$^i2_!s5$!#sh$_i2`!s5$!$#Y$`i2a!s5$!$#Z$ai2b!s5$!to%b!s+$A!s+$B!s+$Ci2c4__p!sd%ci2d4__p!sc%di2e4__p!sb%ei2f4__p!$$?$fi2g4__p!$$?$gi2h4__p!uE%h!#YPn!#[J%|f7O2f@O2Q!$$9'7!#`+'fAO2f8!$$9/Q5CfCO2Q!$$,&f9!#ci'f>O2fB!sT1!#\U$A!#tk%4p!$$n+6:!#hS+;!#i5%!#hP%f9O2fC!$%X0I!$_8$!#^Q%!sc-!#j$%=!si&!#i}0!sx+:O2fD!sx1L!$_d%!#ei$!$&M-?!t]/2J!sc$E!sc/lf;Q1NfD!$6F$6;O!$&?&;!#wO$<O!v~+!sL$8O2!$f#/D!$dl'!v-+!sV%fF!$e</F!$fO'!sN,23Q1kfS!t'&!$n^$!#wm&!tB&Mf!te$<fT!s<$!sX%V!sX,c!sX06<fW!s2%!sF']!vK%!xO&G!$+R&fGQ1W!sN/OO2fH!tE+6;!#~L,NQ6;!w`&F!#{m$!#xN21!$+tX!s+e!$,^T[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!$|d$b!s+$!$-6/!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!$-Z%Np+01N!wf%!w0+[!s;$!w='p+01M!xb%!sH1MO2S6=!|~&\!s@'fU!wX%N!#nc%lfG!#l:%0fAfGfNfUf\fH!sg$!tK&!$/m'@p+01Pp+01OfOfVf{f]f:fFf>fMf=fTf<f[f;fbfcfdflfmftfup+01Gp+01!sx$Ip+01JO]pB212!$-,$!$0O$E!s+$F!s+$G!s2-H!sD-!$/Y'i3H!#8`%i!s+$K!s+$Li2j3H1!$/C$ji2k3H1!#9$$ki2l3H2!s@%li2m2r!$-i$mi2n2q!s2%ni2o3H2!s3%oi2p3H2!$/'$pi2q3H2!$-g$q!sk'r3H1!$1/$ri2s2r!sR%si2t2q!s2%ti2u3H1!$0p$ui2v3H1!uj%vi2w3H1!$0r$w!tr'x3H1!uM%xi2y2r!t?%yi2z2q!s2%zi2{3H1!tr%{i2|3H1!t:%|i2}3H1!sM%}!s+$j!s+$J!s+$M!s+$N!s+$O!s+$P!s+$!$2>%!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!$1t%!s+$XQ2DQ2m!$,D$2L!s1%!$+x%i2~2L!tb%~!s+$!$28&2;Q2eO1S6>fF!z6%F!~r$>Q4f!~_%eg01J4g01JT!$0Z&O1g01Kh!s5%!#nF1!#n:+g01MCf]!#pM%!{K$]!s0'!s;-Q1Yf_!#q>$6?!#3v0!#n|/2df`!#qx%!#tL&a!#tL/!$e$$O2Q1Y!s2&S6@!#tL0!$eK%!#tL-2|!um$Q2|!#tB3b!#tB4!$db$HQ2~!#t83c!#t84!$d2%!#t50d!#t54!$d2$fe!sM'g01N4S6Ag01NP!sD&S6BeQ6Bf4Q35!#sE,Q3!uh$lQ3!$R%$O2f1Q3DQ3Cf9f0f1!$17%0Q3CQ3RpB1120f:Q3TO1!$^$%!sR$?!sR4L!sR&@!sR&I!#@UJ!#pC;v!#p0+kQ3qO!#oY0!#mz$!$\$$!w<$q!sU,!$[L'v!#n9,!s/%y!#qy4O2S6C!tU&!s/~!s/I!#nG_~Q12f4O2S6D!#my'43f6!$[f742f3Q41!#m'G!s=:!#kXJS!#kM6GO3Q4@!#h$~1!#nY'D!#TI'!$[~F!#\,r5hQ!#[g'8!#YSH8!#NL,hQ!#[\$E!#[\~!#[\<5j!u/[jQ!#[Q$F!u/N!#XLQ!$]6A6F!#X4mj!y[+T!#Zf~!#Zf/=!#ZfCE!uXn!#VK'!t\:>O6S6G!#ZfjD!#Zf+!$Y>h@!$Z2m!$Yq$!$^p3!s[@!#tu%!#Y'$S!#rA$6H!#56'!#Xgz!s+$!#WH/!s+$c!s+$d!#<uJ!#U{'1!#U{+8O2f3!#UM04]!$UM$!#Rb&7!#Rb$6!#D:$6!s9%!#Rb:9!$V_$lf7!$VT%!#Rb9!#L\$Nf:!#Rb8:O2S6If>O!#Rb+@!sX,!#Rb1IfAO!#Rb+9!$X629!#Rb&Q4a!$}G$!#Cl$<f9!#F9$!$W}~!$W}?!s+$!#Pm%!#PU&fl!#PR2fl!uR+k!#PL2fkO2Q20Q2Ifn!#DB%JfkflfZ!%HW-Y!sC+Kfmfnf=fCfKfLfSfTfefffhO!#O&$!#Lb$!#N|$Ei302zhpB213!#NN$!#OZ,!s8&W!vi&4yO2e!s8$!#Kg-!#K[:!#PD@X!#AV&!#A6'!#@h%!#@P'!}WC4HQ4N!#:i'!}79!%#<&hO2f!uB%7O4O6S6Lf0O7O6f[!$VU'Q4ef[!$VP'MQ!sI'i313AI!sc$3!#br$~f0O1Q2B!%=1,Q2bQ2c!$Tg+Z!$Tg'2BfGQ2H!#H/%3f1Q2IfZ!$C=$6MQ2L!sR$!$Td&2B!#NC%M!{_&g01OaS6NQ1B!%>Z$GO1O1f]!$YI+6OQ4dg01P?S6PQ3XQ11!~f%O2S6Qg01Q_S6R!~y&2<!s%%f[!$gg/4!ux$S6SO1S6TO1S6UO2S6V!$h425}!sN%W!$gA%6XO2S6Yg01R?S6!z8$[Q6VO4Q3XQ6QQ!tF,;Q6[O1S6\!s1$YO1S6]!sM51NfY!{$&^!s3&IQ4!s_$_O2S6`!sY;IQ!u2%aO2S6b!s;+1aO1S6cO2S6d!sa=!uX,S!$ik'6eO2S6f!sJ3T!sE'gO2S6h!szC!u1%i!sY%jO2S6k!tD55t!tD,lO2S6m!s}8X!$-/$6n!s3%!v/%o!sQ56o!sG%1IQ6WO1S6pO2S6q!sz:1IQ6iO1S6rO2S6s!s;+!$mT'!y1%O1S6tO1S6uO2S6v!ss:!uY%w!sk55!sb$x!sp'yO2S6z!t`=!wW,!%X2'S6{O2S6|!sJ6JQ1;O!$nm+6}O2S6~!t+@6!x6$S70O2S71!s@0!wS$S72O2S73!tqG!%WP0!u['!s$/S74O2S75!sc68Q!%cm/76O2S77O4Q2MQ6QO1S78!#PH<S79f]f\fGfKfF!$`m,<Q6Y!$v;$7:!#3o$7;!u2$kQ1n!#[C&!~g'\Q!~J$7<Q!~'$7=!s`&>!#g\$lfHQ7<O2O2O1S7?!sj1HfHO2S7@!sM%1NQ2DQ7=!#\t%G!#>O$!#WW%n!#?N+Z!#XA$!t,+!s9$6_!sU=6a!sU5cO2S7A!sX<e!sX5g!t/>j!sU5l!sU;Y!}>$!sU,6`!sN66`!sv0YQ6p!sv=6r!tM2YQ6u!sU86k!sN3y!s}>{!s}5}!sU=70!sU472!sU>4!sU56!sU+3D!s1&!s$2S7BO!$g@+!zq+6Y!zf&!%t:$kQ!z$21NQ2IQ7>!sL&!#r2$!tL$4i!t>$!s}0!%XQ$!s`%7:!$l/+6VO2S7E!uF6Q7!#rs%!$l[-7C!{'-S7F!wP1^!s~-!xp&S7G!sJ1b!sJ-d!sJ'H!sJ1f!sJ-h!sJ'I!sJ1k!sJ-m!sJ'J!sJ1n!sJ-o!sJ'K!sJ1o!sJ-q!sJ'L!sJ1s!sJ-v!sJ'M!sJ1w!sJ-z!sJ'N!sJ1|!sJ-~!sJ'O!sJ071!sJ,73!sJ'P!sJ15!sJ-7!sJ'Q!yw$S7RO2S7SO2S7TO2S7UO2S7!xS$WO2S7XO2S7YO2S7ZO2S7[O2S7\O2Q2d!$pE&7]!$`U+\Q!$`U-\!#yj&1Y!s2+!#MS&S7^Q2k!s=&S7_!$`[2]!s?&`!u/$Q7`!sf&!sd'aQ2o!sK+b!$`a2^!s?&cO2!uw$c!#h=/S7dQ2s!sK+e!$`g/_!#s>$!#hC+S7fQ2u!s>&S7g!$`m/!te%f`!sS,hQ2I!s=&S7i!sM&a!s6&j!t3$dQ!$nq%S7k!$r,+4o!v[/Q4o!v\,!s3,!t6,lQ2k!s>'S7m!$r;24!$dR$S7!%UH%7!%UH0S7oQ2o!sL,p!v`2Q4!$cR$S7q!va&q!va2rQ2s!sL,s!$rR/4y!s=&t!vf0uQ2u!sB,v!$r[/4|!s=&wQ4|!sY,x!su$!sB'y!sS'~!s7&z!vn%fi!#Fo$7{!#oC+j!#oC/j!#lL%Q1Y!s2+!t4,|Q2k!s=&S7}!$dl2k!s?&!%T^%7!%T^0S80Q2o!sK'81!$dr2l!s?&!#S{%82!vf183Q2s!sK+4!#of/m!s<&5!vd/86Q2u!sA+7!sW,6Kfn!sL,8Q6J!z;&o!sR&9Q1!$ds238O1S8:Q1kQ!$dU&!vw$8;O2S8<!$cjhQ!#C|%!s%$!#oE%l!#nH6!s/%jQ3z!#lD%3|O!%Ia,S8=!#lV2~Q12f2O2S8>!#l7'6Df3!#lP-S8?!$ZDY49!#a0:6O6O7S8@!#c{Y!#m5B!$Ho/8A!sVB!#Tt$!#h_&O7S8B!#`{`!%>#$!%;n&S8C!#cef@!$<S'!#a}'S8D!t$,!#m|mM!s+4S!$E6%6UO2S8EO3S8F!s9'XO2S8GO3!#eU5!w>F8!#l<-O8O8S8H!#cT[!|<4!#45%|f3O2S8If4O2S8JQ!%uI$1!{`%KQ1lf2f4O!s4$L!sW$Nf5!#`h$!sW$M!s:,O!#cI$S8!#?P$!#L2,4!v;&O!v0$!sd%!$z0$f5Q8OO!#bv-!s+>!#`t<Af0Q20!$0F,}fjf~f:f]fufxO9S8!$'D$!$/gY!s+$x!s+$!$/`%!s+$!$+^$y!s+$z!s+${!s+$|!s+$!$,&~!$,&%1Q7FQ7\Q2dQ!#PX%!#>1+7>!#>1+7D!#>%$!#Ho&8Q!%#-0!s>&!%1;3!x-']!x-&R!x-,S8S!sr&T!#:Y$8T!#>C/Q2oQ!sI&!#>=2!s}+^!s}&U!|7&V!t$&W!t$&X!#:u%X!%#W3!sI&!%lf1!s}&_!s}&Y!s}&Z!s}&!#E&$!%#m1!s<'!%2K0!sp&`!sp&\!sp&]!sp&!#Cd$Q8^!sp,IQ!s<'!sj2a!sj&_!sj&`!sj$!sQ+!%2t$2<fb!sN&a!sN&b!x>2!sL%c!sL&c!sL&d!#C^/8d!vX&e!x^%!s6+f!x^1!s>&!x^8fd!t1&g!t1&!%s;%8i!xV&i!xV5h!xV=fe!su&j!su&k!su&!#jk%8l!xK5k!xK:ff!sr&m!sr&n!x@8n!x@:fg!se&o!se&p!x5&p!x50p!x54fh!s_&q!{f%!x&,f!v'%S8r!#Kn+j!#Kn/j!vL&!#DK$2!#H708s!#DK$!sj%t!#Kn2!vI'u!w@&u!w@0S8v!#DK$!sK%w!#Kn2!%;x$S8x!w/&x!#DK1y!#DK$!sK%z!#Kn/m!vv3S8{!#DH$!sT%|!#Kn/!w6%!#DO-}!#on$!sS%~!sM&!#Jm%90!{]&5!#^:%91!{K/f!%?m$S92!{@092!vf,!s3,!t@+93Q2k!s>'S94!{@5f!%;k$S95!sJ&!#vE$Q96!vs197Q2oQ!sL+8!{;5fs!sp&9!sJ&:!w#%9:!w#19;Q2sQ!sL+<!{62ft!sm&=!w349>Q2uQ!s?&S9?!%?p2!%<i$S9!#Gw$Q9@!s`,A!vK$!#H8%9B!sZ,v!$Me$!s>%!#ol$dfw!#I4$9D!#LI+x!#LI/x!#LI,x!#LI29EQ2k!s=&S9F!#LI/5!$N$$Q5=!#L?09GQ2o!%3#&9H!#L?/!%2a$HQ5>!vg2IQ2s!%3-&9J!#L5/!%2B%!v[/KQ2u!%2|&9L!$<{/!$>F$f!#Oj+9MQ5@Q12Q5AQ!#L/0Q8:Q8<fM!#L5$9NQ1kQ!%1A&!yG%S9OQ5EQ!%0|~!$VOH!#Le15X!$=53u!%+q+!%/G-!#M&'r!#i&+!%/P$9P!s|&!s/+!$>345]!%/=2I!%-E+WQ!%-y&S9Q!%-|55Z!s/'!%,t&!%1H5vO3S9R!u#4!%/_$cO2S9!uD+x!$>j/!uA-O2S9!%1d,!t[9!tR+W!u[4X!vY,RQ!%/5-!t++U!vI'!s/+T!s/4U!s/a!wT-!$?[IS9V!%/#C5af7!%-x,!#R7,!#RN'!s8&f5Q5fO4O4f<!sh043f4Q5b!%/L,5d!$@Q0O4S9W!%-G|!$87'S9XQ6GO7S9Y!$<^C!$AXa8!$AX+5iQ5h!$AM,S9Z!$APY!#Ub9?!$9JB5n!$zO1S9[!uw[L!uwVm!%%50S9\!uwZ!$7TE5u!x[+]!vO;@O6S9^O7S9_!u}~!u}$!#UZ-8Q8EO3S9`Q8GO3S9a!$}m6@O3S9bQ5uO3S9c!vR+!#XO`Xg01SZQ!$}dK!$|_tOQ!$|A]4O!$GX$9d!#X9,S9e!u=~!u=35~!u2Z5~!$G[$9f!u20g!#`GY!~xQAO6S9h!t{A9f!$EG/S9i!$EJ<68Q5g!$GRt5l!tqBd!tq2j!$G=_!%@#'S9kQ5o!$F}i5j!#`N+!$QU&S9l!t$`!%<t$!$G$'S9m!twa8Q2YQ!$zX'S9n!unf4D!#e-+!&1h'9o!t$,!};P!%:#C!~u/@Q4Q!&#_+9p!#d0&!s$1S9q!$Ht{[!s+$\!s+$]!s+$^!#dv%B!$I49B012e!s+$f!s+$g!#IL_!#eu'5!$tz$S9r!$Io+5!$Io+=!$II$!#LA+s!%y/'<!#Kp't!$xy+!$yO&2Jf<!&[V$!sa,u!#O#'!s}$BO2S9v!$w<-Q2<f9!#X[$9w!#aC%!st'7O2S9xf?O2S9y!#YH+B!$K0$>!$J91Nf=!$KU$!$K,-=!$KU;?!&H0+!&q6$!$KN2H!s|&@!$KN8@O2S9zfIO!$KN+K!sX,cO2S9{!s[-9zfLO!$KQ+@!#i%$=O!$KQ&!%\-$Q1Hf@!$w5-@!#i{$A!sk$fRQ!&^v&@!$-#'!#i]F!s+>S9|!sSJ!$v_l!$vGM!$Lj']!$0|$z!v8'!$v0%!$L~'!$u{%!s>$L!$vH6L!x\%U!#Xj%!zQ$NO!$v1%NfUfO!sL$!s~&!$v,0!sA$NfVfzf:fF!$u}'cfkflfsftp+01F!$u|1OSS9!#kw$!#m9^!$us/!s+$!#lm$k!s+$l!s+$m!s+$n!s+$o!s+$!&[K$q!sJ-!%~+$s!s+$!&[Z$u!s+$v!s+$w!sz-!#nS$!#nA~!#nADGQ7[Q7]Q7^Q7_Q7aQ7bQ7dQ7eQ7fQ7gQ7hQ!$-'$!$,y$7kQ7lQ7mQ7oQ7pQ7rQ7sQ7uQ7vQ7xQ!$&f$!$&[$7{Q7|Q7}Q80Q81Q83Q84Q86Q87Q!$#j'!$#`3!#ZW$!#Z2e!#7-%!$Q|2!#RF$8>f1!&H},9~!#RBC!#HFsS!#HF_SQ61!%80-6S:0!#=oY!t{I4=!t{_!#|>%_O2O3S:1!#>W&:2!#>W$!#>8FS:3Q!#<I/Nf0!#9y$1!#3s$1!s9%!#9y3S:4!sY,1!#ay$2!sY%2!s9%6_O2S:5O2S:6!#826!#73'S:7f0fjf|f[O3S:!%$7$!#z3~!#z3~!#z3<HQ7Z!~p~!~p~!~pW!~[E!|i~!|'-aO2!|qfc!|q%9!~y-!|nK:!v?&!|>16a!|>5cO2S:;!#AG8!|;-<Q!|1~!|1~!|1FIQ7Y!|1~!|1~!|1~!|1~!|1%e!|1hgO2!#<%/!|-K=!|-9e!|-5g!#JL:!|'->!|'~!|'~!|'GJQ7X!|'~!|'~!|'~!|'~!|'%j!|'4S:?!|-Wl!|-Z@!|-9j!|-%S:A!|1/l!|1FB!|1~!|1~!|1GKQ7W!|1~!|1~!|1y!{~Q!$K~I!#MA'3!#MA1C!}F~SQ5p!#:C2!#LVPDQ!#LV,!%CD$!#LN-!%'P2S:E!|~/3o!#:-%!#L:CFf0fjf{f\O3S:!|Y%!|w~!|w~!|w?LQ7V!#:&~!#:&~!#:&w!{bx:1!#Btcp!#9lYH!v%&!{l+:5!#Bm2p!#9bEIQ!{i~!{i~!{iFMQ7U!{i~!{i~!{i~!{it!{63r!#Krgu!{|ZJ!{|3!{p%r!#Kr4u!|'FK!|'~!|'~!|'GNQ7T!|'~!|'~!|'~!|'W!#K2Xy!{FZL!{F0!#Jy0y!{8FM!{8~!{8~!{8GOQ7S!#8=~!#8=~!#8=~!#8=~Q6{!#8=g}!{uZNQ!#8=7{!#8=4}!|'FO!|'~!|'~!|'GPQ7R!|'~!|'~!|'~!|'~!|'$70!|'g72!|'ZP!|'870!|'4!%;V&!|'@Q!|'~!|'~!|'GQQ3D!|'~!|'~!|'~!|'~!|'%4!|'h6!|'ZR!|'94!|'56!|'FS!|'~!|'~!|'C6A!$]c$!s$7Q2DQ6Y!&&y'!s1$!%[5'DQ7:!sA+!s1$!'16'!%B'-[fGO2Q!%F956\!%BE,]!wG$1Q7\O!&'C%TAS:TQ79fGO2eO7Q6NQ1BQ6O!'5d$GO1O1Q4dQ!%[~$!%ZN/<Q6VQ6ZO2S:Uf[!%Zo7:UO1S:VQ2;Q6VO1S:W!%W35dQ!%X>$rO2S:X!sG4fXQ!%Rs$eO2S:YO4Q!%RO+S:Zf^f]fGfM!%R=2!$~H%:!%CM%:\!st$!v6-2<Q7<!sK&]!%Km'f!v7$O1S:^!sT,!%Qu1<!%Qu?7A!%P611r!sN7fY!%M11!#ek&O!%M1&S:_O2O!%Lw4V!uH&`!uH&!tx/!}3$Q2IQ:!%Dk%:a!%Lw3!s}0!%Lw-:[!y@+f[O2S:b!uS41NQ:\!%Lv4:`!%Lv-:c!z?1d!sR,:X!sJ'd!v'0X!sI-Y!sI'e!%I9$:fO2S:gO2!#9N~!#9N~!#9N=!$O12!%>B,!%=nD!%=7D!%;qD!%;DD!%:d~8F!%:5X!%<R'!$U'&S:h!%:5l8JQ8LQ8MQ!%9=-8O!%9'0!%:0$!$NKF!#:z'!s+$!%9&/Q!%8c~!%8c~!%8cB:cQ:gQ2dQ!#6~%!%&~+:]!%&t+:aO2Q1Y!#4[+iO!%3'/!s>&!%3'58R!#7`%!%-x%:k!w]$Q:!%-J$!%2y-!sI&!%2y58U!sk&!%-A%:mO2Q1HQ:m!%2o3!sI&!%2o28!%ds%:!%2e7:!%2e88\!s[&!%-M$Q:o!%2[-!s<'!sU,_!%7U38a!vs28c!%7'0c!uG&p!v~%!s6+q!v~1!s>&!v~38g!sU&!'v2%:r!vs4!sI&!vs38!wU's!vh&s!%6Y4j!vh58m!v]7!s<'!v]/8!v<&8!vR08!vR08q!s4+8rQ8sQ8tQ8vQ8wQ8yQ8zQ8{Q8|Q8}Q!%2v$!%2l$91Q93Q94Q97Q98Q9;Q9<Q9>Q9?Q9AQ!%/,$!%-s$9DQ9EQ9FQ9GQ9HQ9IQ9JQ9KQ9LQ!%+:BQ9NQ!%'y~!%'yN!$}t,!$|MD!${YD!$zUD!$yLD!$xHD!$w9~V!v4$`Q4>Q!$vY6!$gN~!$gN~!$gNE9rQ9sQ9tQ9uQ!$f'-9wQ!$e],!$an~!$andQ!$_b~!$_b~!$_b~!$_bF:dQ:f!$A`~!$A`~!$A`~!$A`p:9!#Z=b1r!#Z=Yt!v%&!$AJ':;!#Z61!#QX&!#Z6?u!$A@~!$A@~!$A@C:e!#c;~!#c;~!#c;~!#c;$:C!y}Kv!y}'EQ1kQ!%`F%!yv&e!yvFw!#a-~!#a-~!#a-JQ2DQ6V!#`t+V!#`t0:[!sA+:[!#`t9:UfGO2Q!#Z75:V!#Y8,W!#Y8$Q:gO2O2eQ:TQ:Z!#`o%f<O6O!&hS$!&f&%!x/$~f0O1i321si331li341gn200113200021113311134i352s!&@:$!&ze$Y!&@:$?Q!+Wl$!'no,<fV!%P6$:x!&@;+?Q2HfC!#\o&f!#Lc$!'if$S:y!uu$x!v8/?Q1NQ:y!#\c$BO2!#c$$fXQ1vfCO!+YU'!s1$S:z!&BM$!s4&{!#c>8!%#l$W!%#l$:|!%Z&$:}!#cS%~Q:|!#cT8~O1S;0!s1$}O1S;1!&7c7U!%O_$;!s3&6_O2S;!&868UQ6aO2S;4!s3&cO2S;5!sQ;eO2S;6!s3&gO2S;7!sQ;jO2S;8!s3&lO2S;9!sQ8T!&>0$;:!s3%!tz%;!sQ5;;!sG&pO2S;<!sr:6rO2S;=!s3&uO2S;>!sQ;!tp$?!s3&yO2S;@!sQ;{O2S;A!s3&}O2S;B!sQ:70O2S;C!s3&2O2S;D!sQ;4O2S;E!s3&6O2S;F!#h&/!%L@5;GfYfXfCfGfB!#h</:}!#U%$;!%TH$S;I!t6$!#h<0!z4%X!z4%;J!z4%;K!s`&L!&|Y$lfDQ;!%\H$1S;!&/{02HfDO2S;N!sM%!#h\$;K!&;SBV!$sv$!t,+!s9$!&;S<V!$k5$!sU2!zX$O!sX<e!sX5g!t/>j!sU5!&;S;U!$P]$!v<,3!sN6;3!sv0U!&;S=U!$?i$!sU2!&;S8;8!sN3y!s}>{!s}5!&;S;U!#~{$!sU1!&;S<U!#vM$!sU2!&;SE;PO!#mZ5:}!zf&Q!zf&!z$2!#mZ$;L!sL&R!#6{$!tL+2HO2S;S!tH$!t/0!#md-;HfC!sW%CQ:|O2S;T!uP6Q;I!t'%!sR+1NQ;Q!#me-;U!wZ1!sR-!xz'S;V!sJ14!sJ-5!sJ'W!sJ16!sJ-!&8E&;X!sJ18!sJ-9!sJ'Y!sJ1:!sJ-;!sJ'Z!sJ1;!sJ-!&Fi&;[!sJ1=!sJ->!sJ'\!sJ1?!sJ-@!sJ']!sJ1A!sJ-B!sJ'!#s&0;C!sJ-D!sJ'_!sJ1E!sJ-F!sJ'`!#qJ$;aO2S;bO2S;!~x$dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO!'y=&W!%g/,;l!%kA/X!#>n$;m!#cV/;!#a@$O2Q1Y!s3,!%>s';nQ2k!s>'S;o!#gV3E!s@&p!uF$Q;!%pn$!%f\';qQ2o!sL,r!#gQ3!+0#%;!#c\%;!#c\0S;tQ2s!sL,u!#cb,j!%g>-;vQ2u!+i9';w!sN-nQ2!+'S'S;xQ!+/^$2r!s+$df^!#?9%y!%jD+_!%jD/_!%jD&6?!v7/zQ2k!'%5&;{!&7`2!'%#$S;!'$2%;!'$20S;}Q2o!sK+~!%jG/6@!v%%6@!v%1<0Q2s!'%V&<1!%jG,{!v$/<2Q2u!+gH&<3!sM-~fc!sL,4Q2I!+g6&<5Q12Q31Q!#MC1!#duj!#>Z&!s%-!%iL1!'#'/IQ1!+Z'$<6Q3h!%hU+i!%f=29S!sC,!%g}'x!s:2<6Q3y!s:6jO3Q!+[/0!&8C2<7!%e;=42!%d9-f2!%e5540!&8]1<8!%dZY!&8]<8O6O7S<9!#f:C!#YNU!%_~%!'Oz&!tQ;9!tQ%:!#ge~12Q6H!%_\,PQ5~!%bw-<;!tLC!#[[@Rg01ULS<<!$v\,<=!sz+!&6W$!#hkg!#hG&!#gi;kQ8If6O2S<>!#3X'f6!'I[$S<?!'G+/3!'G+'9x!'I{-S<@!#OC$f7!#>@$4O2S<A!ss$Nf7!#|\$!t2$B!s:,!,EX%S<C!tF&!#G~'6!#G~$<D!&7G,!%O?'<DO!#}CI!#i?T!#hs%!,&$'JO2Q20!+J&1qf^frf:!+I~%iflO>S<!#We$!#X=^!#WY$!#X=-!#^]u;UQ;kQ2dQ!#LL%!#=G+;L!#==+;R!#=5%L!#=51Q2k!s;'!&7D;Y!x'&F!&7D,<!'E9$S<!$5=$Q<H!#=L/Q2oQ!sI&!&7D;Z!s}&I!s}/J!s}&K!#:`$<K!#zA3!sI&!#=5+7;!#z91!&:I'!sH'8QQ7>!sH+7D!s:$T!{h$dQ8V!vV28Z!#}E0!&qb$!v^%!s3+!#}?/Z!v^88!$%n%<!%Qb$Q<L!vA4!sI&!#}?3!&T1%<M!u|&M!#}?4`!uZ22IQ!&7y&!#}?1b!v+3fQ8d!sH+8e!s:$i!v+&!&Rs&<N!&U3,y!v/,7t!v#%!&Rh%!#37-OQ2k!&S$'<P!v,07!+C:%7w!uz0S<QQ2o!&S&'<R!v$07!%Uu%7z!#@U1SQ2s!&SN'<T!u{051!u{3S<UQ2u!s?'S<V!$$B/5!$'B%5!u@-W!so$!#G&%<!sP+3!s7&Y!vJ%!&RW&<Z!#C~+m!#C~+85!vH$!&RL%!vG/[Q2k!&Rc&<\!#C~/6!{^$lQ6K!#Ct0<]Q2o!&}s&<^!#Ct/89!vE%89!vE2_Q2s!&SG&<`!&/=/p!s<$!vC0aQ2u!s>&S<b!&/=/q!s<$fq!sS,cQ2I!s=&S<d!sM&r!s6&!yh$!$&=:!$&7~!$&7E!s%%!#Dj1!&,C'!&']+\O3S<f!&'`+!#DR2g!&/X/y!#D11S<g!t2&!s/+!&/F'!+9#'!&+{'!+7</x!so,!&,^4!+:+&!+6g'!+6N'!+5p'9S!tt-!&-q1!&,i&<h!tl'!s/O!vM5!v?5!&0\/!v45i!t4=i!s/4h!va3<i!&-\K<j!#HG>3f4Q!+6:%!+5q/!+5P,5f!&-z-!#HJ$k!#HJY9XQ9^O7S<l!#F_Z!&,QU!'H''5nO3!&,\1<m!#IcY9]Q9hO7S<n!#Hy~1!&%m,!+vE:G!+']2S<o!#L0}x!#L0&5gO7S<p!$4W~12Q!&+N-9bQ5xO3S<q!$4e4!u_Q!%|ZB4CQ4!&2J0<r!xV~!xV,9a!$JG$!&2U+y!+9#$<s!ujL!$_8FGQ4QO3Q!#Nb-!s}C!&,@D!&'Vr5oQ!&&fBs!&&fuwQ!&&9>9kQ6!'}KG!&%+D!&$WD!&$&D!&#J\|Q!%~j;<t!s93!$>F~!$>F'_!s+$`!#U1/B!%~z~!s%,!#EL$|f6!%}~$S<u!&#$+6!#FH'f?!#T[$!#D++v!#VU+>!%zm$S<w!#VU/8!'v[1=!'yu$!si,x!si,?!#n{$S<y!&#02:!#P0%z!&#018O2S<{!tF%!&N&'Q1kfGQ8;O2S<}!sp2Q2<f<!ss&~!#P}+Q1NQ<{fBO2S=!+dw,?Q1NfAQ2GO2S=1!'LR0@!%m$$:O2Q1lf:Q9{!#Wb/!sO%fBf!+_n$!'y8$B!'LK;!&iS&C!&#{8CO2S=2fN!s<$!sX%P!sX,!'LK0=2f!,D~$!sF+]!'~1%!x>%CQ!&#x&C!&#x-C!#ZT$D!tE+=1fB!u2%B!sF%!&$$j=3!s_V!$EDl!'wm-!&$@Up+01A!'w[6AO!&$Q,@!&$96!#kS%1[f!&i@$fM!#QX%lfF!#TI%0f@fFfMfTfG!sX$!t<&!#]7'?p+01Cp+01BfNfnfUf:fEf=fLf<fSf;fZf[f_f`fgfhfyfzf{f|OWS=!#4c$!#]Y^r!#\],!$G[4!$G'~!$G'm;VQ;jQ;lQ;nQ;oQ;qQ;rQ;tQ;uQ;vQ;wQ!#r11;yQ;zQ;{Q;}Q;~Q<0Q<1Q<2Q<3Q<4Q!#oQ|Q:3Q:7f0f^fpfOO3S=!#9f$!#bb~!#bbhWQ;i!w#~!w#m:Q:<Q!vu~!vuqXQ;h!vu~!vum=Q:>!vu~!vurYQ;g!vu~!vum@Q:B!vu~!vurZQ;f!vu~!vumDQ:Ff0f^fofPO3S=!$GV$!w#~!w#j[Q;e!w#~!w#mHQ:IQ!vu~!vuq\Q;d!vu~!vumJQ:K!vu~!vur]Q;c!vu~!vumLQ:M!vu~!vur^Q;b!vu~!vumNQ:O!vu~!vur_Q;a!vu~!vumPQ:Q!vu~!vur`Q3D!vu~!vumRQ:S!vu~!vun!%DYB:}!$bH+}!$bc0;H!sA+!s1$!$bc7~fCO2Q!$O55;0!$JQ,!+TR$1Q;kO!$bc&;GfC!%DT-:zfZ!$`<'Q!$`<::|!$`#$=7fW!$_~7=7O1S=8Q2;Q:|O1S=!$^&5;5!$S:$1rO2S=:!%DT4TQ1NfT!%DT$=;!%DT0=<fZfYfCfI!$[>2|!$3[$=!'5?%=!-65$!v1-2<Q;J!sK&?!$SH'f!%@U&=@!sT,!$Zv1J!$Zv?;O!$Y71!%DT9U!$V21!%DT4=AO!$Ux6!$0?%=!'7#$kQ!tx/1!$Ux&=?!sL&C!$Ux+!$Un%!s}0!$Un-=!$RF+fWO2S=D!uS41NQ=>!$Um4=B!$Um-=E!v/15!sR,=:!sJ'!'jp/fT!sI-!$TX&=G!$R0$=HO2S=IO2!#4;~!#4;i!#l6;!$J+,!$I>D!$H_D!$GVD!$FRD!$Ex,!%BB$O!$Ex~!$Ex&<>Q<?Q<@Q<AQ<BQ!$D]-<D!$DK0f6O!$DJ~112BQ!$Cq~!$Cqn=EQ=IQ2dQ!#5#%!$=8+=?!$=8+=!|T$Y!~\'!$@90!s;&!$Cq5<F!#5^%!$B`%=!$:$%=K!sm&!sk'oQ!sI&!$C_5<I!sk&!$bz%=!$@O%=!$@O4!sI&!$<z+:\!$@G1:!'S@2:iQ:]!sH+:a!s:$!~O%dQ8U!v228Y!$CM0!'yX$!v:%!s3+!$CM/Y!v:88!'rE%=N!v/&N!v/4!sI&!$CM3!'q,%=O!u|&O!$CM4_!uZ22I!%D-'!$CM1a!v+3qQ8!$Z+'Q:p!s:$r!|m$NQ<OQ<PQ<QQ<RQ<SQ<TQ<UQ<VQ<WQ!$@^$!$@S$<ZQ<[Q<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ!$=o$!$=e~!$=ei!$8<,!$7KD!$7+D!$5uD!$5VD!$4<D!$3K~!$3K$`Q4>Q!$3=M!$2L~!$2L-`!$2L'!$2>6!$'M~!$'M~!$'M[<uQ<vQ<wQ<xQ!$%z-<zQ!$%T,!$%J1<~!$%8$!$%-,!#}7~!#}7|Q!#{+~!#{+~!#{+r=FQ=H!#Sr~!#SrktQ:u!#o=~!#o=o=G!#Wi~!#WinvQ:w!#Wi~!#WivQ2DQ:|!#WW+|!#WW0=!+CR&L!s1%!#WW6=7fCO2Q!#Pw5=!$}v,=!$}v%Q=IO!#WW&=<!#WW%f8!%;<'!%;6$Yf0O1!%;#8pB2135i362N!u{$36i372NA!s2$7i383SP!v0$38Q22f@!-q~%fB!s/'1f0!,-`$!t8$2O4i392W!s4$39i3:2E!s2%:!sP$2n201100001012!s/$00i3;2a!%<S$;i3<4SAR'!s4$<i3=4PV!s4&=i3>2A!xU$3>i3?2A!tg%?i3@2NX!t4$@i3A2HC!s2$!#:U$!,8b$0i3B5KEEP!t[%Bi3C4NEW!s[%Ci3D3WM4!s3$Di3E3MU!s3%Ei3F3WM3!s3$Fi3G3MU!s3%Gi3H3SZ!sM%Hi3I3SZ0!s3$Ii3J3SAR!s3$Ji3K3PV!s3%Ki3L3LO!tf$3Li3M4SP!,;R$3Mi3N4SP47!s4$Ni3O3LOS!s3$Oi3P3LOH!s3$Pi3Q2HP!s2$Qi3R1!sJ%Ri3S2pv!s2$Si3T2lo!s2$Ti3U3spZ!s3$Ui3V2m!u$%Vi3W2m!uA%Wi3X2m!v7%Xi3Y1m!s1$Yi3Z2FK!s2$Zi3[3LBL!s3$[i3\2LB!s2$\!s+$2i3]3RNG!s3$]i3^1!sP%^o").
Qed.
End ZcIInitKitC.
