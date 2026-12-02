                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                             
                                                                                                               
                                                                                         
                                                                                                                     
               
                                                                                                                 
                          
                                                                                                  
                                                                                                       
                                                                                                              
                                                                                                        
                                                                                                                 
                                                                                      
                                                                                                                
                                                                                                         
                                                                             
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzOsM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzTmM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzFlM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdLoop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdFl2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzFlA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzFlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzFlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzFlA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma dispatch_h_FLAGS' : forall flush s c r g H, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) H, g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_FLAGS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with FLAGS by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Section P22.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                                                                 
              
  Lemma fl_crcG : forall s c r1 n0 (R3 : bvmap 5 word) (Mx : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mx ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mx ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mx (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    exists R4 Mx',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_C) Mx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_F) Mx' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mx'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mx'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mx' (FA + 512) 8 (Z.shiftr (S + 108) 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3)
      /\ (forall p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p Mx Mx').
  Proof using C FP.
    intros s c r1 n0 R3 M1 T1 HM1 C512_1 HX RG Hck HF G25 G26 G23 G29'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1 in HM1.
    set (s1 := iset_flags s (swrap32 (ir_hold r1))) in *.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by first [ solve [ clear - Rbt Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb1 Rhold1; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia) ].
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by first [ solve [ clear - X1; lia ] | lia ].
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (ia_fs v _ _ 448 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    pose proof (ia_fs v _ _ 400 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C400.
    assert (L512 : Z.land (swrap32 (ir_hold r1)) 512 = Z.land (ir_hold r1) 512)
      by (apply land_swrap32; [lia | reflexivity]).
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (ir_hold r1) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
                             
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Efl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (ir_hold r1) = iset_check s1 c1)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1, hcrc_on; fold s1; cbn [is_flags is_wrap s1 iset_flags];
            unfold s1; cbn [is_flags is_wrap iset_flags]; rewrite L512;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Efl.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_head iset_flags w_s] in Cck.
      pose proof (ia_fs v _ _ 352 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ia_fs v _ _ 160 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C160.
      pose proof (la_map_N _ _ _ HM1) as MN. unfold mapped, IA_NFR in MN.
      assert (WN1 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M1 y <> None)
        by (intros y Hy; apply MN; lia).
      pose proof (ifl_hc_on M1 R3 FA S (ir_hold r1) (is_wrap s)) as W. iaA_feed W.
      specialize (W NF ((S + 56) / 2 ^ 3) (is_check s)). iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "FLHCON-LEFT" T end.
      destruct W as (R4 & MS4 & K1 & K10 & K11 & K12 & K19 & K20 & FR4).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS4.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R4 M2 d ifl_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R5 & M3 & MS5 & A10 & A2 & FR5 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R5 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzLib.bytes2_val _ _). }
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352_3.
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480_3.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
        by (intros y Hy; apply MS3'; lia).
      pose proof (ifl_hc_ret M3 R5 FA S FK c1 ((S + 56) / 2 ^ 3)) as W. iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "FLHCRET-LEFT" T end.
      destruct W as (R6 & MS6 & B1 & B15 & B29 & FR6).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      exists R6, (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))|].
      split; [exact (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                       ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia))|].
      split; [exact HM4|].
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 512 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C512_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact G25|]. split; [iaA_keepr; exact G26|]. split; [exact B29|].
      intros p.
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| exact (MF3 p)]. unfold M2.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
    all: assert (Efl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (ir_hold r1) = s1)
           by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1, hcrc_on; fold s1; unfold s1; cbn [is_flags is_wrap iset_flags];
               rewrite L512;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Efl.
    all: assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ifl_C) M1 s6a_rom) (mkst R4 (zw ifl_F) M1 s6a_rom)
                         /\ (forall q, reg_in q [10; 11]%bv = false -> getr R4 q = getr R3 q)).
    1: { pose proof (ifl_hc_off M1 R3 S (ir_hold r1) (is_wrap s)) as W. iaA_feed W.
         destruct W as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { pose proof (ifl_hc_w0 M1 R3 FA S (ir_hold r1) (is_wrap s)) as W. iaA_feed W. exact W. }
    all: destruct MS4 as (R4 & MS4 & FR4).
    all: exists R4, M1.
    all: split; [exact MS4|]. all: split; [exact T1|]. all: split; [exact HM1|]. all: split; [exact C512_1|].
    all: split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    all: split; [iaA_keepr; exact G25|]. all: split; [iaA_keepr; exact G26|]. all: split; [iaA_keepr; exact G29'|].
    all: intros p; apply MFRAMEA_refl.
  Qed.

  Section X.
    Hypothesis XCh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA2.harm_EXTRA_coreAT.

                                                                                                            
    Lemma fl_modeX_h : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) hb g0 g s1 c r1 n0 Rb Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g Mb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->                                    
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_TIME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) H) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0), g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s1 c r1 n0 Rb Mb T HH0 Hm RI HM C512 HX HF RG G25 G26 G29 PIe SB0 MF0 N4.
      pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MS; lia).
      pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
      rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
      pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      pose proof (ifl_mode Mb Rb FA S) as W. iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "FLMODE-LEFT" T end.
      destruct W as (R2 & MS2 & B5 & B23 & FR2).
      assert (Hput : 0 <= ir_put r1 <= NO) by lia.
      assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) Mb TIME C HM Hput1) as HM1.
      cbn [wset_s w_s] in HM1.
      pose proof (lmemA_rset v (mkW (iset_mode s1 TIME) c (irset_next r1 n0))
                    (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl eq_refl) as HM2.
      cbn [wset_r] in HM2.
      set (M1 := wbytes Mb (zw (S + 8)) (Z_to_le_bytes 4 16182)) in *.
      assert (T1 : ck_tabs_shz0 M1)
        by (exact (ck_tabs_w v C Mb (S + 8) (Z_to_le_bytes 4 16182) T ltac:(lia) ltac:(cbn; lia)
                     ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
      assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) Mb M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g Mb M1 (ir_put r1) RI Hput MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 Mb M1 MF0 MFw) as MF1.
      destruct (tm_fromQ_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                  T1 HH0 eq_refl RI1 HM2 C512_1
                  (LXA_flX v s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(cbn [ir_next irset_bits irset_hold]; iaA_keepr; exact G25)
                  ltac:(cbn [ir_have irset_bits irset_hold]; iaA_keepr; exact G26)
                  ltac:(cbn [ir_bits irset_bits irset_hold]; exact B5)
                  ltac:(cbn [ir_hold irset_bits irset_hold]; exact B23)
                  ltac:(iaA_keepr; exact G29)
                  PIe ltac:(cbn [ir_bits irset_bits]; lia)
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                        cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(cbn [ir_next irset_bits irset_hold]; lia))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.

                                                                                                                     
                                                                           
    Lemma fl_okX_h : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) hb g0 g s c r1 n0 R1 Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g Mb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA2.fse v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 57344 = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->                                    
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_TIME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) H) c
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0),
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_text g (Z.land (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 8) 1)))
             R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r1 n0 R1 Mb T HH0 Hm RI HM C512 HX HH Hm8 Hres PIe Hck SB0 MF0 N4.
      pose proof HH as (HF & G25 & G26 & G12 & G23 & G29 & RG & B16).
      cbn [w_r] in G25, G26, G12, G23, B16.
      pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
      assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
        by first [ solve [ clear - Rbt Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb1 Rhold1; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia) ].
      assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
      assert (G29' : getr R1 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact G29).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      assert (W28 : forall y : word, S + 28 <= bv_unsigned y < S + 32 -> Mb y <> None) by (intros y Hy; apply MS; lia).
      pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
      pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
                                      
      pose proof (ifl_ok Mb R1 FA S (ir_hold r1)) as W. iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "FLOK-LEFT" T end.
      destruct W as (R2 & MS2 & A15 & FR2).
      set (s1 := iset_flags s (swrap32 (ir_hold r1))) in *.
      assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
      pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) Mb (swrap32 (ir_hold r1)) C HM Hput1') as HM1.
      cbn [wset_s w_s] in HM1. rewrite bytes4_swrap32 in HM1.
      set (M1 := wbytes Mb (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1, MS2.
      pose proof (ck_tabs_w v C Mb (S + 28) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
      fold M1 in T1.
      assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) Mb M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g Mb M1 (ir_put r1) RI Hput1 MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 Mb M1 MF0 MFw) as MF1.
      assert (HX1 : LXA v (mkW s1 c r1)) by exact (LXA_flset v s c r1 _ HX Hm (swrap32_range _)).
      destruct (rec_facts v C RNG hb g0 g M1 _ RI1 HM1)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
      pose proof (ia_fs v _ _ 528 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C528_1.
      pose proof (ia_fs v _ _ 480 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C480_1.
      pose proof (ia_fs v _ _ 448 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C448_1.
      pose proof (ia_fs v _ _ 400 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C400_1.
      assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M1 y <> None)
        by (intros y Hy; apply (la_map_f _ _ _ HM1); lia).
                                                                                                                 
                                      
      pose proof (ifl_t1 M1 R2 FA S H (ir_hold r1) 0 0) as W. iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "FLT1-LEFT" T end.
      destruct W as (R3 & MS3 & A15' & FR3).
      set (t := Z.land (Z.shiftr (ir_hold r1) 8) 1).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdFl2.bit8 (ir_hold r1) ltac:(lia)) in MS3. fold t in MS3.
      replace (zw H) with (zw (H + 0)) in MS3 by (rewrite Z.add_0_r; reflexivity).
      assert (Ht : 0 <= t < 2).
      { unfold t. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
      pose proof RI1 as (_ & _ & HR1 & _).
      pose proof (hrepA6_text v RNG hb g M1 t HCg HR1 Ht) as HR2.
      pose proof (recinv_rec v C RNG hb g0 g (gzh_set_text g t) M1 0 (Z_to_le_bytes 4 t) (ir_put r1)
                    RI1 ltac:(lia) ltac:(cbn; lia) Hput1 HR2
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)) as RI2.
      assert (Hputw : 0 <= ir_put (w_r (mkW s1 c (irset_next r1 n0))) <= NO) by (cbn [w_r ir_put irset_next]; lia).
      pose proof (lmemA_hrec v C RNG (mkW s1 c (irset_next r1 n0)) hb g M1 0 (Z_to_le_bytes 4 t) HM1 HCg Himg AmH
                    ltac:(intros y Hy; apply WH; lia) ltac:(lia) ltac:(cbn; lia) Hputw) as HM2.
      set (M2 := wbytes M1 (zw (H + 0)) (Z_to_le_bytes 4 t)) in HM2, MS3, RI2.
      assert (T2 : ck_tabs_shz0 M2)
        by (unfold M2; apply (ck_tabs_rec M1 (H + 0) 80); [unfold amem_rng in *; lia | lia | cbn; lia | exact T1]).
      assert (C512_2 : cell s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3))
        by (unfold M2; apply cell_write_other; [exact C512_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MF2 : MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M2).
      { eapply MFRAMEAH_trans;
          [exact MF1
          | unfold M2; apply (mfah_rec v hb g0 _ M1 M1 0 (Z_to_le_bytes 4 t));
            [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
          | intros x Hx; exact Hx]. }
      destruct (fl_crcG s c r1 n0 R3 M2 T2 HM2 C512_2 HX RG Hck
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G23)
                  ltac:(iaA_keepr; exact G29'))
        as (R4 & Mx & MS4 & Tx & HMx & C512x & HF4 & A25 & A26 & A29 & MFx).
      pose proof (recinv_mf v C RNG hb g0 _ M2 Mx (ir_put r1) RI2 Hput1 (MFx (ir_put r1))) as RIx.
      destruct (fl_modeX_h w0 M0 hb g0 (gzh_set_text g t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (ir_hold r1)) c r1 n0 R4 Mx Tx HH0
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact Hm)
                  RIx HMx C512x
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact HX1)
                  HF4
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))); exact RG)
                  A25 A26 ltac:(rewrite Z.shiftr_div_pow2 by lia; exact A29) PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1;
                        destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1))));
                        cbn [iset_check iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  (mfah_step v hb g0 _ _ M0 M2 Mx MF2 (MFx (ir_put r1))) N4)
        as (R5 & M5 & pc5 & MS5 & POST).
      exists R5, M5, pc5. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
               (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))).
    Qed.
  End X.
End P22.

Theorem harm_FLAGS_simAT_of : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA2.harm_EXTRA_coreAT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS.
Proof.
  intros XCh. unfold harm_stmtAT. intros v RNG w Rb Mb hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_FLAGS' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (recinv_init v RNG hb g Mb HC HR) as RI.
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  assert (NI32 : 0 <= ca_NI v < 2 ^ 32) by lia. assert (NO32 : 0 <= ca_NO v < 2 ^ 32) by lia.
  destruct (ifl_nb v C RNG FP s c r Rb Mb HM HF HV RG H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdFl2.harm_FLAGS_leave_h s c r g (ca_hd v) (mkW s c r1) HN).
       pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
       pose proof (fa_ofA_bounds (ca_sp v)) as (Fa1 & Fa2). unfold IA_SAVE in *.
       pose proof (lmemA_next v (mkW s c r) r1 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia)) as HMw.
       cbn [wset_r] in HMw.
       set (Mw := wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))) in *.
       assert (HP : arm_postA v (mkW s c r) Mb (ALeave (mkW s c r1)) R1 Mw pca_leave).
       { cbn [arm_postA]. split; [reflexivity|].
         split.
         - unfold loop_postA.
           split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                   assert (Eta : forall r', LMEMA v (mkW s c r') Mw -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) Mw)
                     by (intros [] Y; exact Y);
                   exact (Eta r1 HMw)|].
           split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
           split; [apply sbA_refl | exact LR].
         - cbn [w_r]. rewrite Ep. unfold Mw.
           apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]. }
       exists R1, Mw, pca_leave. split; [rewrite ifl_A_eq; exact MS1|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) Mb R1 Mw pca_leave HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  pose proof HH as (_ & _ & _ & _ & _ & _ & RG1 & _).
  pose proof RG1 as (_ & _ & _ & Rb1 & Rhold1 & _). cbn [w_r] in Rb1, Rhold1.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by first [ solve [ clear - Rbt Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb1 Rhold1; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia) ].
  pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) Mb HM eq_refl Ep Eo Er El) as HM1.
  cbn [wset_r] in HM1.
  pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1.
  assert (L255 : Z.land (swrap32 (ir_hold r1)) 255 = ir_hold r1 mod 2 ^ 8).
  { rewrite land_swrap32 by first [lia | reflexivity]. change 255 with (Z.ones 8). apply Z.land_ones. lia. }
  assert (LRES : Z.land (swrap32 (ir_hold r1)) 57344 = Z.land (ir_hold r1) 57344)
    by (apply land_swrap32; [lia | reflexivity]).
  destruct (fl_badX v C RNG FP (mkW s c r) Mb Rb s c r1 (ir_next r) R1 Mb ltac:(rewrite ifl_A_eq; exact MS1) HM1 HX1 Hm
              HH ltac:(cbn [w_s]; apply sbA_refl) ltac:(cbn [w_r]; apply mfA_refl) ltac:(cbn [w_r]; exact Ep))
    as (BM & BF).
  destruct (Z.eq_dec (ir_hold r1 mod 2 ^ 8) 8) as [M8|M8].
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdFl2.harm_FLAGS_bad_h s c r g (ca_hd v) r1 MSG_unknown_compression_method HN);
         [| left; split; [rewrite L255; exact M8 | reflexivity]].
       destruct (BM M8) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r)
                (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                              (icset_msg c MSG_unknown_compression_method) r1)) Mb R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [F0|F0].
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdFl2.harm_FLAGS_bad_h s c r g (ca_hd v) r1 MSG_unknown_header_flags_set HN);
         [| right; split; [rewrite L255; exact M8 | split; [rewrite LRES; exact F0 | reflexivity]]].
       destruct (BF M8 F0) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r)
                (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD)
                              (icset_msg c MSG_unknown_header_flags_set) r1)) Mb R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP). }
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdFl2.harm_FLAGS_run_h s c r g (ca_hd v) HH0 r1 HN ltac:(rewrite L255; exact M8)
             ltac:(rewrite LRES; exact F0)).
  assert (Hck : 0 <= is_check s < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
  destruct (fl_okX_h v C RNG FP XCh (mkW s c r) Mb hb g g s c r1 (ir_next r) R1 Mb T HH0 Hm RI HM1 C512 HX1 HH M8 F0
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA3.pinvc_fl_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN ltac:(rewrite L255; exact M8)
                 ltac:(rewrite LRES; exact F0)) Hck ltac:(cbn [w_s]; apply sbA_refl)
              ltac:(cbn [w_r]; rewrite Ep; apply MFRAMEAH_of; apply MFRAMEA_refl)
              ltac:(InflNb6a.a7nb_in HH))
    as (R2 & M2 & pc2 & MS2 & POST).
  exists R2, M2, pc2. split; [| exact POST].
  rewrite ifl_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
Qed.
End FXG.
