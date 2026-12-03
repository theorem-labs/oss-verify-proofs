                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                
                                                                                                                
                                                                                 
                                                                                                        
                                                                                                                 
                                                                                                                    
                                                                   
                                                                                                                   
                                                                                                                 
                                                                                                                  
                                                                                                                 
                                                                                                           
                                                            
                                                                                                              
                                                                                                                      
                                                                                                                 
                                                                                                                      
                                                                                                               
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AdlNullF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkNullPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHd1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdHdM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1LibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA16.
                                                                                                       
                                                                          
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].
Local Ltac feed_arith :=
  lazymatch goal with
  | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac | |- _ < _ <= _ => idtac
  | |- _ < _ < _ => idtac | |- @eq Z _ _ => idtac | |- ~ (@eq Z _ _) => idtac | |- _ \/ _ => idtac
  end; first [ (hide_disj17; lia) | lia ].
Local Ltac feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ =>
      match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | feed_arith | (iaA_keepr; feed_arith)
                                       | eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma is_head_gz : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s.
Proof. intros s. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz. destruct (is_wbits s =? 0); destruct s; reflexivity. Qed.

Section PH17.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Lemma hd_badCh : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R5 m a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_D) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 a)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16209))
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_ok m a -> -1 <= m <= 27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c m) r1) Rb M0 Mb R' M'.
  Proof using C.
    intros s c r r1 Rb M0 Mb R5 m a HX RG HM MS HF5 G17 G23 G5 OK Hm Ep Eo Er Ei El.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (lmemA_msg v (mkW s c r) Mb m a C HM ltac:(cbn [w_r]; lia_h17) OK) as K1. cbn [wset_c w_c] in K1.
    pose proof (lmemA_upd_mode v (mkW s (icset_msg c m) r) _ BAD C K1 ltac:(cbn [w_r]; lia_h17)) as K2.
    cbn [wset_s w_s] in K2.
    pose proof (lmemA_next v (mkW (iset_mode s BAD) (icset_msg c m) r) r1 _ C K2 Ep Eo Er El ltac:(cbn [w_r]; lia_h17))
      as K3. cbn [wset_r] in K3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1LibA.LXA_hbad v s c r1 m
                  (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) Hm) as HX5.
    exists R5, (wbytes (wbytes (wbytes Mb (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
                       (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
    split; [exact MS|]. split; [exact K3|]. split; [exact HX5|]. split; [exact HF5|].
    split; [exact G17|]. split; [exact G23|]. split; [exact G5|].
    split; [cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia_h17|].
    split; [cbn [w_r]; lia_h17|]. split; [cbn [w_r]; lia_h17|].
    split; [unfold same_blocksA; cbn [w_s iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity|].
    split; [exact Ep|].
    cbn [w_r].
    assert (L8 : Z.of_nat (length (Z_to_le_bytes 8 (I0 + ir_next r1))) = 8) by reflexivity.
    assert (L4 : Z.of_nat (length (Z_to_le_bytes 4 16209)) = 4) by reflexivity.
    assert (L8a : Z.of_nat (length (Z_to_le_bytes 8 a)) = 8) by reflexivity.
    eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; left; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
    apply MFRAMEA_w; [lia_h17 | rewrite L8a; lia_h17 | intros x Hx; rewrite L8a in Hx; right; right; right; right; lia_h17].
  Qed.

  Lemma hd_mpreCh : forall s c r1 (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    exists R4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA3.ihd_M) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q).
  Proof using FP.
    intros s c r1 w0 Rb M0 Mb R1 R3 Hw W1 Hd MS3 FR3 HM0 HH.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    pose proof (la_rod _ _ _ HM0) as Mrod.
    pose proof (fa_img _ _ FP) as FpI.
    pose proof (ihd_z1_ok Mb R3 (is_wrap s) (ir_hold r1)) as W.
    repeat (feed1 W).
    destruct W as (R4 & MS4 & FR4).
    exists R4. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)|].
    intros q Hq. rewrite FR4 by (eapply reg_in_sub; [| exact Hq]; reflexivity).
    apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

  Local Ltac bad_ctx HM :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 40 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C40;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 224 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C224;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 408 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C408;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 480 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C480;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 488 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C488; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD in C488;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 504 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C504;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in C504; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in C504;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM) as MSm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MSm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_Z _ _ _ HM) as MZm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MZm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM) as MFm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MFm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpF v RNG FP C) as FpF; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpS v RNG FP) as FpS; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpSs v RNG FP C) as FpSs;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZ v RNG FP) as FpZ; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZs v RNG FP C) as FpZs;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_FK v C) as HFK.
  Local Ltac bad_ctx_a HM :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 40 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C40;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 224 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C224;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 408 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C408.
  Local Ltac bad_ctx_b HM :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 480 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C480;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 488 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C488; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD in C488;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 504 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C504;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in C504; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in C504.
  Local Ltac bad_ctx_c HM :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM) as MSm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MSm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_Z _ _ _ HM) as MZm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MZm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM) as MFm; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MFm;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpF v RNG FP C) as FpF; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpS v RNG FP) as FpS; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpSs v RNG FP C) as FpSs;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZ v RNG FP) as FpZ; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZs v RNG FP C) as FpZs;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_FK v C) as HFK.

  Lemma hd_bhCh : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb M0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 ->
    (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 <> 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_incorrect_header_check) r1) Rb M0 Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb M0 Mb R1 R3 HE HM Hw Hbd MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_rod _ _ _ HM) as Mrod.
    pose proof (fa_img _ _ FP) as FpI.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (la_map_Z _ _ _ HM) as MZm. unfold mapped in MZm.
    pose proof (la_map_f _ _ _ HM) as MFm. unfold mapped in MFm.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (W48 : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mb y <> None) by (intros y Hy; apply MZm; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply MFm; lia_h17).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
                                
    assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ihd_Z1) Mb s6a_rom) (mkst R4 (zw ihd_BH) Mb s6a_rom)
                    /\ (forall q, reg_in q [11; 13; 14; 15]%bv = false -> getr R4 q = getr R3 q)).
    { destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W1|W1].
      - pose proof (ihd_z1_w Mb R3 (is_wrap s) (ir_hold r1)) as W. repeat (feed1 W).
        destruct W as (R4 & MS4 & FR4).
        exists R4. split; [exact MS4|]. intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity.
      - destruct Hbd as [Hbd|Hbd]; [contradiction|].
        pose proof (ihd_z1_bad Mb R3 (is_wrap s) (ir_hold r1)) as W. repeat (feed1 W). exact W. }
    destruct MS4 as (R4 & MS4 & FR4).
                                                            
    pose proof (ihd_bh Mb R4 FA S ZP (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
    repeat (feed1 W).
    destruct W as (R5 & MS5 & R5_15 & R5_17 & R5_5 & FR5).
    apply (hd_badCh s c r r1 Rb M0 Mb R5 MSG_incorrect_header_check
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate____str__1 HX RG HM).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5)).
    - unfold LFIXA. iaA_keepr. repeat split; first [exact R5_15 | assumption].
    - exact R5_17.
    - iaA_keepr. exact G23.
    - exact R5_5.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_incorrect_header_check. lia_h17.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

  Lemma hd_mbadCh : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb M0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 <> 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_unknown_compression_method) r1) Rb M0 Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb M0 Mb R1 R3 HE HM Hw W1 Hd Hm MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreCh s c r1 (mkW s c r) Rb M0 Mb R1 R3 Hw W1 Hd MS3 FR3 HM HH) as (R4 & MS4 & FR4).
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    bad_ctx_a HM. bad_ctx_b HM. bad_ctx_c HM.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (W48 : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mb y <> None) by (intros y Hy; apply MZm; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply MFm; lia_h17).
    assert (Hm' : Z.land (ir_hold r1) 15 <> 8) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia_h17; exact Hm).
    pose proof (ihd_mbad Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
    repeat (feed1 W).
    destruct W as (R5 & MS5 & R5_1 & R5_15 & R5_17 & R5_5 & FR5).
    apply (hd_badCh s c r r1 Rb M0 Mb R5 MSG_unknown_compression_method
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate____str__2 HX RG HM).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - unfold LFIXA. iaA_keepr. repeat split; first [exact R5_15 | exact R5_1 | assumption].
    - exact R5_17.
    - iaA_keepr. exact G23.
    - exact R5_5.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_unknown_compression_method. lia_h17.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

  Lemma hd_wbadCh : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb M0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 = 8 ->
    15 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_window_size)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 - 4))) Rb M0 Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb M0 Mb R1 R3 HE HM Hw W1 Hd Hm Hwl MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreCh s c r1 (mkW s c r) Rb M0 Mb R1 R3 Hw W1 Hd MS3 FR3 HM HH) as (R4 & MS4 & FR4).
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    bad_ctx_a HM. bad_ctx_b HM. bad_ctx_c HM.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (W48 : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mb y <> None) by (intros y Hy; apply MZm; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply MFm; lia_h17).
    pose proof (ihd_wbad Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
    repeat (feed1 W).
    destruct W as (R5 & MS5 & R5_1 & R5_15 & R5_17 & R5_5 & R5_23 & FR5).
    apply (hd_badCh s c r _ Rb M0 Mb R5 MSG_invalid_window_size
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate____str__3 HX (RGA_drop4 v s c r1 RG ltac:(lia_h17)) HM).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - unfold LFIXA. iaA_keepr. repeat split; first [exact R5_15 | exact R5_1 | assumption].
    - exact R5_17.
    - exact R5_23.
    - exact R5_5.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_invalid_window_size. lia_h17.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

  Lemma hd_wbad2Ch : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb M0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 = 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_window_size)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 - 4))) Rb M0 Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb M0 Mb R1 R3 HE HM Hw W1 Hd Hm Hwl Hw0 Hwlt MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreCh s c r1 (mkW s c r) Rb M0 Mb R1 R3 Hw W1 Hd MS3 FR3 HM HH) as (R4 & MS4 & FR4).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    bad_ctx_a HM. bad_ctx_b HM. bad_ctx_c HM.
    pose proof (isl_wbits s6a_segs _ _ _ S _ _ (la_sc _ _ _ HM)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    assert (Hwb : 0 <= is_wbits s < 2 ^ 31) by lia_h17.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (W48 : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mb y <> None) by (intros y Hy; apply MZm; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply MFm; lia_h17).
    assert (W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
                                                                                                              
    pose proof (ihd_wbad2 Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
    repeat (feed1 W). specialize (W (is_wbits s)). repeat (feed1 W).
    destruct W as (R5 & MS5 & R5_1 & R5_15 & R5_17 & R5_5 & R5_23 & FR5).
    apply (hd_badCh s c r _ Rb M0 Mb R5 MSG_invalid_window_size
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate____str__3 HX (RGA_drop4 v s c r1 RG ltac:(lia_h17)) HM).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5).
    - unfold LFIXA. iaA_keepr. repeat split; first [exact R5_15 | exact R5_1 | assumption].
    - exact R5_17.
    - exact R5_23.
    - exact R5_5.
    - right. vm_compute. left. reflexivity.
    - unfold MSG_invalid_window_size. lia_h17.
    - exact Ep.
    - exact Eo.
    - exact Er.
    - exact Ei.
    - exact El.
  Qed.

  Lemma hd_okCh : forall s c r r1 (Rb : bvmap 5 word) (M0 Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb M0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 = 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA12.hd_okw s c r1) Rb M0 Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb M0 Mb R1 R3 HE HM Hw W1 Hd Hm Hl15 Hwk MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (_ & HX & _).
    destruct (hd_mpreCh s c r1 (mkW s c r) Rb M0 Mb R1 R3 Hw W1 Hd MS3 FR3 HM HH) as (R4 & MS4 & FR4).
    unfold hd_okw.
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    assert (Hput0 : 0 <= ir_put r <= NO) by lia_h17.
    pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 4) (2 ^ 4) ltac:(lia_h17)) as Bm.
    assert (Hlen : 8 <= ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15) by lia_h17.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (isl_wbits s6a_segs _ _ _ S _ _ (la_sc _ _ _ HM)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    assert (Hwb : 0 <= is_wbits s < 2 ^ 31) by lia_h17.
    pose proof (ia_fs v _ _ 32 _ HM ltac:(unfold ia_fslots; ia_inl)) as C32.
    pose proof (ia_fs v _ _ 40 _ HM ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (WS : forall y : word, S + 28 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (L4 : forall z, Z.of_nat (length (Z_to_le_bytes 4 z)) = 4) by (intros z; reflexivity).
    assert (L8 : forall z, Z.of_nat (length (Z_to_le_bytes 8 z)) = 8) by (intros z; reflexivity).
                                                                                                             
                                                                                                         
    assert (OKW : exists R5 R6 M2, mstepsF s6a_segs RNG (mkst R4 (zw ihd_M) Mb s6a_rom) (mkst R6 (zw ihd_ADL) M2 s6a_rom)
       /\ (forall q, reg_in q [10; 11; 13; 14; 15]%bv = false -> getr R5 q = getr R4 q)
       /\ getr R6 1 = zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x46e8))
       /\ getr R6 10 = zw 0 /\ getr R6 11 = zw 0 /\ getr R6 12 = zw 0
       /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R6 q = getr R5 q)
       /\ LMEMA v (mkW (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)
                                               else s) (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) c r) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) Mb M2).
    { pose proof (Z.pow_le_mono_r 2 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) 15 ltac:(lia_h17) ltac:(lia_h17)) as P15.
      pose proof (Z.pow_pos_nonneg 2 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) ltac:(lia_h17)) as P0'.
      assert (Hl7 : ir_hold r1 / 2 ^ 4 mod 2 ^ 4 <= 7) by lia_h17.
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      -                                                                                                           
        pose proof (ihd_wok0 Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
        feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. specialize (W (is_wbits s)). repeat (feed1 W).
        destruct W as (R5 & MS5 & B10 & FR5).
        assert (B10' : getr R5 10 = zw (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 - 8)) by (rewrite B10; f_equal; lia_h17).
        pose proof (lmemA_upd_wbitsA v C (mkW s c r) Mb (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) HM Hput0) as K1.
        cbn [wset_s w_s] in K1.
        pose proof (la_sh _ _ _ K1) as (Zs1 & _).
        pose proof (ia_fs v _ _ 32 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C32'.
        pose proof (ia_fs v _ _ 448 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C448'.
        pose proof (la_map_S _ _ _ K1) as MS1'. unfold mapped in MS1'.
        assert (WS' : forall y : word, S + 28 <= bv_unsigned y < S + 72 ->
                      wbytes Mb (zw (S + 68)) (Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) y <> None)
          by (intros y Hy; apply MS1'; lia_h17).
        pose proof (ihd_ok (wbytes Mb (zw (S + 68)) (Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) R5 FA S
                      (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as W2.
        repeat (feed1 W2).
        destruct W2 as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v _ _ (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) C K1 Hput0) as K2.
        cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput0) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17].
      - assert (Hge : ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s)
          by (destruct Hwk as [Z0|G]; [contradiction | exact G]).
        pose proof (ihd_wok Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
        repeat (feed1 W). specialize (W (is_wbits s)). repeat (feed1 W).
        destruct W as (R5 & MS5 & B10 & FR5).
        assert (B10' : getr R5 10 = zw (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 - 8)) by (rewrite B10; f_equal; lia_h17).
        pose proof (ihd_ok Mb R5 FA S (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as W2.
        repeat (feed1 W2).
        destruct W2 as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v (mkW s c r) Mb (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) C HM Hput0) as K2.
        cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput0) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]. }
    destruct OKW as (R5 & R6 & M2 & MS6 & FR5 & D1 & D10 & D11 & D12 & FR6 & HM2 & MF2).
    set (s3 := iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
                                     (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) in HM2.
                                                                                      
    pose proof (la_sh _ _ _ HM2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk2).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia_h17).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia_h17).
    assert (A2' : reg_get R6 2 = zw CSP) by (change (reg_get R6 2) with (getr R6 2); iaA_keepr; exact F2).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkNullPfA.adler32_null_run6aF_ok RNG M2 R6 CSP
                (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x46e8)))
                ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia_h17) ltac:(lia_h17)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM2); unfold ADLER_FR6A, IA_CSTK in *; lia_h17)
                (la_inv _ _ _ HM2) (proj1 (la_rt _ _ _ HM2))
                ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M2 CSP 22 Hm8 H16 ltac:(lia_h17) Stk2)))
                ltac:(apply ret_ok_even; reflexivity) D1 A2' D11 D12 Rimg
                ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia_h17
                                      | unfold ADLER_FR6A, IA_CSTK in *; lia_h17]))
      as (R7 & M3 & MS7 & A10 & A2 & FR7 & AG7 & GR7 & INV7 & STK7).
    pose proof (lmemA_stk v (mkW s3 c r) M2 M3 22 C HM2 ltac:(lia_h17) AG7 GR7 INV7 STK7 Hput0) as HM3.
    pose proof (mfA_stk v C (ir_put r) M2 M3 22 ltac:(lia_h17) AG7 GR7) as MF3.
                                                                                                            
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ _ 328 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C328.
    pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 504 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504; unfold SHB in C504.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_Z _ _ _ HM3) as MZ3. unfold mapped in MZ3.
    pose proof (la_map_f _ _ _ HM3) as MF3m. unfold mapped in MF3m.
    assert (WS3 : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M3 y <> None) by (intros y Hy; apply MS3'; lia_h17).
    assert (WZ3 : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M3 y <> None)
      by (intros y Hy; apply MZ3; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M3 y <> None)
      by (intros y Hy; apply MF3m; lia_h17).
    assert (A10' : getr R7 10 = zw 1) by exact A10.
    set (mode := if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE).
    assert (Em : mode = (if Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0 then 16191 else 16189))
      by (unfold mode; destruct (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0); reflexivity).
    pose proof (ihd_after M3 R7 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1)) as W.
    repeat (feed1 W). specialize (W mode Em).
    destruct W as (R8 & MS8 & E1 & E15 & E17 & E23 & E5 & FR8).
                                                                                                
    pose proof (lmemA_ck1 v C s3 c r M3 HM3 Hput0) as K2.
    pose proof (lmemA_upd_mode v (mkW (iset_check s3 1) (icset_adler c 1) r) _ mode C K2 Hput0) as K3.
    cbn [wset_s w_s] in K3.
    set (r' := irset_bits (irset_hold (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) 0) 0).
    pose proof (lmemA_next v _ r' _ C K3 Ep Eo Er El Hput0) as K4. cbn [wset_r] in K4.
    pose proof (LXA_hok v s c r r' (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) mode HX ltac:(lia_h17) Hlen
                  ltac:(unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0)); [right | left]; reflexivity)
                  Ei Er) as HX4.
    exists R8, (wbytes (wbytes (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                               (zw (S + 8)) (Z_to_le_bytes 4 mode))
                       (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
    unfold hd_pre.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4
                    (mstepsF_trans s6a_segs RNG _ _ _ MS6 (mstepsF_trans s6a_segs RNG _ _ _ MS7 MS8)))|].
    split; [exact K4|]. split; [exact HX4|].
    split; [unfold LFIXA; iaA_keepr; repeat split; first [exact E15 | exact E1 | assumption]|].
    split; [exact E17|]. split; [exact E23|]. split; [exact E5|].
    split; [cbn [w_s is_mode iset_mode]; unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0));
            unfold HEAD, DICTID, TYPE, MEM; lia_h17|].
    split; [change (0 <= ir_put r1 <= NO); lia_h17|].
    split; [change (0 <= ir_next r1 <= NI); lia_h17|].
    split; [unfold same_blocksA; cbn [w_s];
            destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
            cbn [iset_mode iset_check iset_flags iset_dmax iset_wbits is_self_blk is_window_blk is_wbits];
            (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia_h17 | reflexivity]|].
    split; [exact Ep|].
    cbn [w_r].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; left; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; right; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
    eapply MFRAMEA_trans; [| exact MF3].
    exact MF2.
  Qed.
End PH17.

Theorem harm_HEAD_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD.
Proof.
  unfold harm_stmtAT. intros v RNG w R M hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_HEAD (ca_flush v) s c r g (ca_hd v) Hm).
                                                 
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput0 & _). cbn [w_s w_c w_r] in Rput0.
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv PI.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  pose proof HX as (X1 & _). cbn [w_s] in X1.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|W0].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHdM.harm_HEAD_raw_h s c r g (ca_hd v) W0).
    destruct (hd_rawP v C RNG FP s c r R M HE PI W0 N4) as (R' & M' & pc' & MS & HP).
    exists R', M', pc'. split; [exact MS|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r) (ARun tt (mkW (iset_mode s TYPEDO) c r)) M R' M' pc' HC
             ltac:(cbn; exact Hhd0) ltac:(cbn; lia_h17) ltac:(cbn; lia_h17) HR HP). }
  assert (Hw : 0 < is_wrap s < 8) by lia_h17.
  destruct (ihd_nb v C RNG FP s c r R M HM HF HV RG W0 ltac:(lia_h17) H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR & HMw)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHdM.harm_HEAD_leave_h s c r g (ca_hd v) (mkW s c r1) Hw HN).
       destruct (hd_leaveP v C RNG s c r r1 R M R1 HE MS1 LR HMw Ep Eo Er Ei El) as (R' & M' & pc' & MS & HP).
       exists R', M', pc'. split; [exact MS|].
       exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) M R' M' pc' HC
                ltac:(cbn; exact Hhd0) ltac:(cbn; lia_h17) ltac:(cbn; lia_h17) HR HP). }
  pose proof HH as (_ & _ & _ & _ & _ & _ & _ & RG1 & B16).
  pose proof RG1 as (_ & _ & _ & Rb & Rhold & _). cbn [w_r] in B16, Rb, Rhold.
                                             
  assert (GZ : (Z.land (is_wrap s) 2 <> 0 /\ ir_hold r1 = 35615) \/ (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615)).
  { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W2|W2]; [right; left; exact W2|].
    destruct (Z.eq_dec (ir_hold r1) 35615) as [Hg|Hg]; [left; split; assumption | right; right; exact Hg]. }
  destruct GZ as [(W2 & Hg) | Hng].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHdM.harm_HEAD_gz_h s c r g (ca_hd v) r1 Hw W2 HN Hg).
    destruct (hd_gzP v C RNG FP s c r r1 R M R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El) as (R' & M' & pc' & MS & HP).
    exists R', M', pc'. split; [exact MS|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r)
             (ARun tt (mkW (iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) FLAGS) c (irset_bits (irset_hold r1 0) 0))) M R' M' pc' HC
             ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w w_s]; cbn [is_head iset_mode]; rewrite is_head_gz; exact Hhd0)
             ltac:(cbn; lia_h17) ltac:(cbn; lia_h17) HR HP). }
                                                                                                                
  destruct (hd_zpreh v C RNG FP s c r r1 R M R1 hb g HC HR HE Hw Hng MS1 HH Ep Eo Er) as (R3 & MS3 & FR3 & HM1).
  destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHdM.harm_HEAD_bad0_h s c r g (ca_hd v) HH0 r1 Hw W1 Hng HN).
    destruct (hd_bhCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw (or_introl W1) MS3 FR3 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17]. }
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdHdM.harm_HEAD_run_h s c r g (ca_hd v) HH0 r1 (wrap_odd _ Hw W1) Hng HN ltac:(lia_h17) Rhold).
  cbv beta zeta delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.head_B]. cbn [w_s w_c w_r].
  destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31) 0) as [Hd|Hd]; cbn [negb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.hres_of].
  2: { destruct (hd_bhCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw (or_intror Hd) MS3 FR3 HH Ep Eo Er Ei El)
         as (R' & M' & HP).
       refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17]. }
  destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [Hm8|Hm8]; cbn [negb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.hres_of].
  2: { destruct (hd_mbadCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw W1 Hd Hm8 MS3 FR3 HH Ep Eo Er Ei El)
         as (R' & M' & HP).
       refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17]. }
  destruct ((15 <? ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)
            || negb (is_wbits s =? 0) && (is_wbits s <? ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) eqn:Ewin;
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.hres_of].
  - apply orb_true_iff in Ewin. destruct Ewin as [L|L].
    + apply Z.ltb_lt in L.
      destruct (hd_wbadCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw W1 Hd Hm8 L MS3 FR3 HH Ep Eo Er Ei El)
        as (R' & M' & HP).
      refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17].
    + apply andb_true_iff in L. destruct L as (L1 & L2). apply negb_true_iff, Z.eqb_neq in L1.
      apply Z.ltb_lt in L2.
      destruct (Z.ltb_spec 15 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as [L3|L3].
      * destruct (hd_wbadCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw W1 Hd Hm8 L3 MS3 FR3 HH Ep Eo Er Ei El)
          as (R' & M' & HP).
        refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17].
      * destruct (hd_wbad2Ch v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw W1 Hd Hm8 L3 L1 L2 MS3 FR3 HH
                    Ep Eo Er Ei El)
          as (R' & M' & HP).
        refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP); [cbn; exact Hhd0 | lia_h17].
  - apply orb_false_iff in Ewin. destruct Ewin as (L1 & L2). apply Z.ltb_ge in L1.
    assert (Hwk : is_wbits s = 0 \/ ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s).
    { destruct (Z.eqb_spec (is_wbits s) 0) as [Z0|Z0]; [left; exact Z0 | right].
      cbn [negb andb] in L2. apply Z.ltb_ge in L2. exact L2. }
    destruct (hd_okCh v C RNG FP s c r r1 R M (M1h v M) R1 R3 HE HM1 Hw W1 Hd Hm8 L1 Hwk MS3 FR3 HH Ep Eo Er Ei El)
      as (R' & M' & HP).
    refine (hd_pre_posth v C RNG FP s c r _ R M R' M' hb g HC HR _ HE _ HP);
      [unfold hd_okw; cbn [w_s]; destruct (is_wbits s =? 0); cbn; exact Hhd0 | lia_h17].
Qed.
End FXG.
