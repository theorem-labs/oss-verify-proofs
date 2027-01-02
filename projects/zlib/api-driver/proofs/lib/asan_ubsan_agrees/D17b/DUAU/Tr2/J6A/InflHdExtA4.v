                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                             
                                                                                                                  
                                                                                                                    
                                                                                                                   
                                                                         
                                                                                                        
                                                                                                               
                                                                       
                                                                                                                
                                                                                              
                                                                                                               
                                                                             
                                                                                                           
                                                      
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead
  InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdNamA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExt3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdCom2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast. Local Ltac feed_one W := match type of W with | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end | ?P -> _ => let H := fresh "Hfeed" in assert (H : P) by first [eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)]; specialize (W H); clear H end.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                                                     
Lemma exg_name : forall s c r copy g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g.
Proof.
  intros s c r copy g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g. destruct (gzh_extra g) as [l|]; [| reflexivity].
  destruct (_ <? _); [destruct g; reflexivity | reflexivity].
Qed.
Lemma exg_comment : forall s c r copy g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g.
Proof.
  intros s c r copy g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g. destruct (gzh_extra g) as [l|]; [| reflexivity].
  destruct (_ <? _); [destruct g; reflexivity | reflexivity].
Qed.
Lemma exg_extra_none : forall s c r copy g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g) = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = None.
Proof.
  intros s c r copy g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g. destruct (gzh_extra g) as [l|] eqn:E; [| intros _; reflexivity].
  destruct (_ <? _); [destruct g; cbn; discriminate | rewrite E; discriminate].
Qed.

                                                                                   
Lemma nam_put : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.hres_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_NAME x)))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x)).
Proof. intros x. exact (InflHdOrd.hkp_NAME x). Qed.
Lemma nam_kx : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra (snd x) <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.hres_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_NAME x))) <> None.
Proof. intros x. exact (InflHdOrd.hkn_x_NAME x). Qed.

Section XH.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

  Lemma hext_coreAh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte)
                             hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s < 2 ^ 32 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) hb g Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_EXTRA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR Hm TB HM H512 HX HF HV H29 RG Hck Hhd0 Hlr.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia). clear Xwrap.
    assert (NH : is_mode s <> HEAD) by (rewrite Hm; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hm; cbv; discriminate).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs Mb (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia).
    assert (C25 : cell s6a_segs Mb (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia. apply (cell_mod s6a_segs Mb _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (EF4 : Z.land fb 4 = 0 <-> Z.land (is_flags s) 1024 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 1024) by lia. fold fl.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzCom1.flagb1_bit fl 2 ltac:(lia)). }
    assert (C512 : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H512).
    assert (G29 : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H29).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head is_length w_s] in C92.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (WS92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_retc _ _ _ HM) as C264. cbn [w_r] in C264.
    pose proof (cell_mod s6a_segs Mb (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
                                                           
    assert (TONAME : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte) g1,
               hctxA v RNG hb g1 -> hrepA6 M1 H hb g1 ->
               is_mode s1 = NAME -> LMEMA v (mkW s1 c r1) M1 -> cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
               ck_tabs_shz0 M1 -> LXA v (mkW s1 c r1) -> LFIXA v R1 -> LVARSA v (mkW s1 c r1) R1 ->
               getr R1 29 = zw (Z.shiftr (S + 56) 3) -> RGA v (mkW s1 c r1) -> 0 <= is_check s1 < 2 ^ 64 ->
               is_head s1 = 0 -> 0 <= is_length s1 < 2 ^ 32 ->
               exists R' M' pc', mstepsF s6a_segs RNG (mkst R1 (zw iex_N) M1 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                 /\ harm_postA v (mkW s1 c r1) hb g1 M1 (harm_NAME (mkW (iset_head s1 H) c r1, g1)) R' M' pc').
    { intros s1 r1 R1 M1 g1 HC1 HR1 Hm1 HM1 C5121 TB1 HX1 HF1 HV1 H291 RG1 Hck1 Hhd1 Hlr1.
      replace iex_N with (pca_arm NAME) by (vm_compute; reflexivity).
      exact (hnam_coreAh v C RNG FP s1 c r1 R1 M1 hb g1 HH0 HC1 HR1 Hm1 TB1 HM1 C5121 HX1 HF1 HV1 H291 RG1 Hck1
               Hhd1 Hlr1). }
                                                                                              
    assert (LEAVE : forall (s1 : inflate_state) (r1 : iregs) (R1 : bvmap 5 word) (M1 : word -> option byte),
               LMEMA v (mkW s1 c r1) M1 -> LXA v (mkW s1 c r1) -> same_blocksA s s1 -> LREGA_leave v (mkW s1 c r1) R1 ->
               MFRAMEA v (ir_put r) (ir_put r1) Mb M1 ->
               arm_postA v (mkW s c r) Mb (ALeave (mkW s1 c r1)) R1 M1 pca_leave).
    { intros s1 r1 R1 M1 HM1 HX1 SB1 LR1 MF1.
      cbn [arm_postA]. split; [reflexivity|]. split; [| exact MF1].
      unfold loop_postA.
      split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
              assert (Eta : forall r', LMEMA v (mkW s1 c r') M1 -> LMEMA v (mkW s1 c (irset_ret r' (ir_ret r'))) M1)
                by (intros [] Y; exact Y);
              exact (Eta r1 HM1)|].
      split; [exact HX1|]. split; [exact SB1 | exact LR1]. }
                                                 
    assert (HRtail : forall g1 M1 x, hctxA v RNG hb g1 -> hrepA6 M1 H hb g1 ->
               hrepA6 (wbytes (wbytes (wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                              (zw (FA + 536)) (Z_to_le_bytes 8 x)) H hb g1).
    { intros g1 M1 x HC1 HR1.
      pose proof (hrepA6_S v C RNG hb g1 M1 (S + 108) (Z_to_le_bytes 4 0) HC1 HR1 ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as K.
      pose proof (hrepA6_S v C RNG hb g1 _ (S + 8) (Z_to_le_bytes 4 16186) HC1 K ltac:(lia)
                    ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as K2.
      apply (hrepA6_mframeA v C RNG hb g1 0 0 _ _ HC1 K2 ltac:(lia) ltac:(lia)).
      apply MFRAMEA_w; [lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn in Hy. left; first [solve [clear - EF4 Fa1 HFA HS HZ Hfl Hy Rbt fb fl r s v y; lia] | lia]. }
    replace (pca_arm EXTRA) with iex_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 1024) 0) as [Fx0|Fx1].
    {                                                                                                              
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.harm_EXTRA_skip_h s c r g H Fx0).
      pose proof (proj2 EF4 Fx0) as FB0.
      pose proof (iex_skip Mb Rb FA S ZP fb (I0 + ir_next r)) as W. iaA_feedq W; iaA_feed W. destruct W as (R1 & MS1 & B20 & Fr1).
      set (s1 := iset_mode (iset_length s 0) NAME).
      destruct (ext_tail_mem v C s c r r Mb HM eq_refl eq_refl eq_refl eq_refl Hput TB C512) as (HM1 & MF1 & TB1 & C5121).
      fold s1 in HM1.
      pose proof (HRtail g Mb (I0 + ir_next r) HC HR) as HR1.
      set (M1 := wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
      destruct (TONAME s1 r R1 M1 g HC HR1 eq_refl HM1 C5121 TB1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact H29) RG Hck Hhd0 ltac:(cbn [is_length iset_mode iset_length s1]; lia))
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g Mb M1 (harm_NAME (mkW (iset_head s1 H) c r, g))
               R2 M2 pc2 HC (ZiHdKept.hrel_refl g) HR1 ltac:(cbn [w_r]; lia)
               ltac:(rewrite nam_put; cbn [fst w_r]; lia)
               ltac:(split; [reflexivity | split; reflexivity])
               (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1))
               (CLRSA_noclr hb g g M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g)) HP2);
        intros _ _; reflexivity. }
    pose proof (fun E => Fx1 (proj1 EF4 E)) as FB1.
    set (copy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_copy s r).
    assert (Ecp : copy = (if ir_have r <? is_length s then ir_have r else is_length s)) by reflexivity.
    destruct (Z.eq_dec copy 0) as [Hc0|Hc1].
    {                                                                          
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.harm_EXTRA_zero_h s c r g H Fx1 Hc0).
      destruct (Z.eq_dec (is_length s) 0) as [L0|L1].
      - rewrite L0. cbn [Z.eqb negb]. rewrite L0 in C92.
        pose proof (iex_zero0 Mb Rb FA S ZP fb (I0 + ir_next r)) as W. iaA_feedq W; iaA_feed W. specialize (W (ir_have r)).
        iaA_feedq W; iaA_feed W. destruct W as (R1 & MS1 & B20 & Fr1).
        set (s1 := iset_mode (iset_length s 0) NAME).
        destruct (ext_tail_mem v C s c r r Mb HM eq_refl eq_refl eq_refl eq_refl Hput TB C512)
          as (HM1 & MF1 & TB1 & C5121).
        fold s1 in HM1.
        pose proof (HRtail g Mb (I0 + ir_next r) HC HR) as HR1.
        set (M1 := wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                          (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
        assert (HX1 : LXA v (mkW s1 c r)).
        { apply (LXA_chg v s c r _ _ _ HX NH NB);
            first [ reflexivity | lia
                  | (cbn [is_mode iset_mode s1]; unfold live_modeA, NAME, SYNC; lia)
                  | (cbn [is_mode iset_mode s1]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y)
                  | (cbn [is_mode iset_mode s1]; unfold NAME, FLAGS; lia) ]. }
        destruct (TONAME s1 r R1 M1 g HC HR1 eq_refl HM1 C5121 TB1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                    ltac:(iaA_keepr; exact H29) RG Hck Hhd0 ltac:(cbn [is_length iset_mode iset_length s1]; lia))
          as (R2 & M2 & pc2 & MS2 & HP2).
        exists R2, M2, pc2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g Mb M1 (harm_NAME (mkW (iset_head s1 H) c r, g))
                 R2 M2 pc2 HC (ZiHdKept.hrel_refl g) HR1 ltac:(cbn [w_r]; lia)
                 ltac:(rewrite nam_put; cbn [fst w_r]; lia)
                 ltac:(split; [reflexivity | split; reflexivity])
                 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1))
                 (CLRSA_noclr hb g g M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR_refl g)) HP2);
          intros _ _; reflexivity.
      - rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
        assert (Hh0 : ir_have r = 0) by (rewrite Ecp in Hc0; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
        assert (G17 : getr Rb 17 = zw 0) by (rewrite V17, Hh0; reflexivity).
        pose proof (iex_zerol Mb Rb FA S ZP fb (I0 + ir_next r)) as W. iaA_feedq W; iaA_feed W.
        specialize (W (is_length s) (ir_ret r mod 2 ^ 64)). iaA_feedq W; iaA_feed W. destruct W as (R1 & MS1 & B26 & Fr1).
        pose proof (lmemA_next v (mkW s c r) r Mb C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HMw.
        cbn [wset_r] in HMw.
        exists R1, (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))), pca_leave. split; [exact MS1|].
        refine (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r)) Mb R1 _ pca_leave HC Hhd0
                  ltac:(cbn [w_r]; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w w_r]; lia) HR _).
        apply (LEAVE s r R1 _ HMw HX (sbA_refl s)).
        + cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
          split; [iaA_keepr; repeat split; assumption|].
          split; [iaA_keepr; repeat split; assumption|].
          rewrite B26. apply zw_neg_mod.
        + apply MFRAMEA_w; [first [solve [clear - EF4 HFA fb s v; lia] | lia] | cbn; first [solve [clear - EF4 HFA fb s v; lia] | lia] | intros y Hy; cbn in Hy; left; first [solve [clear - EF4 FB1 Fa1 Fx1 HFA HS HZ Hfl Hlr Hy L1 Rbt fb fl r s v y; lia] | lia]]. }
                                                                              
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.harm_EXTRA_copy_h s c r g H HH0 Fx1 Hc1). fold copy.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc1 |- *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & Cext & Cxl & Cxm & _ & _ & _ & _ & _ & _
                      & _ & Rxl & Rxm & _ & _ & _ & _ & _ & _ & _ & Bx & _ & _).
    pose proof HC as (HD & _ & _ & _ & Fx & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia).
    assert (DFH : H + 80 <= FA \/ FA + 672 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (HD x ltac:(left; lia)))) as Y. lia. }
    assert (W232 : forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
                                                                          
    set (Ms := wbytes (wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 (ir_have r)))
                      (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))).
    pose proof (lmemA_tmp v C (mkW s c r) Mb 232 (ir_have r) HM ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HMsa.
    pose proof (lmemA_tmp v C (mkW s c r) _ 320 (ir_bits r) HMsa ltac:(lia) ltac:(lia) ltac:(cbn [w_r]; lia)) as HMs.
    fold Ms in HMs.
    assert (AGs : agree_out [(FA + 232, 8); (FA + 320, 8)] Mb Ms).
    { unfold Ms. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (MFs : MFRAMEA0 v (ir_put r) (ir_put r) Mb Ms).
    { unfold Ms. apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb Ms HC HR ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MFs)) as HRs.
    assert (TBs : ck_tabs_shz0 Ms).
    { apply (ck_tabs_client Mb Ms [(FA + 232, 8); (FA + 320, 8)]); [| exact AGs | exact TB].
      intros y Hy. exists FA, 672. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
    assert (C232s : cell s6a_segs Ms (FA + 232) 8 (ir_have r)).
    { unfold Ms. apply cell_write_other; [apply cell_write_same | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (C320s : cell s6a_segs Ms (FA + 320) 8 (ir_bits r)) by (unfold Ms; apply cell_write_same; [lia | cbn; lia]).
    assert (C512s : cell s6a_segs Ms (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ Mb Ms); [exact AGs | | lia | lia | exact C512].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    assert (HEADB : exists R1 M1 g1, mstepsF s6a_segs RNG (mkst Rb (zw iex_A) Mb s6a_rom) (mkst R1 (zw iex_P) M1 s6a_rom)
               /\ exP v r copy R1 /\ LMEMA v (mkW s c r) M1 /\ hrepA6 M1 H hb g1
               /\ g1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g /\ ZiHdKept.hrel g g1
               /\ MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M1 /\ ck_tabs_shz0 M1
               /\ cell s6a_segs M1 (FA + 232) 8 (ir_have r) /\ cell s6a_segs M1 (FA + 320) 8 (ir_bits r)
               /\ cell s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { assert (EW : wrap32 (gzh_extra_len g - is_length s) = (gzh_extra_len g - is_length s) mod 2 ^ 32)
        by (unfold wrap32; change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
      destruct (gzh_extra g) as [l|] eqn:Ex.
      - cbn [optrA] in Cext. pose proof Bx as Bx0. cbn [obufA] in Bx0. destruct Bx0 as (Bp0 & Bp1 & Bp2 & _).
        cbn [obuf_fitA] in Fx.
        destruct (Z_lt_le_dec (wrap32 (gzh_extra_len g - is_length s)) (gzh_extra_max g)) as [Lm|Gm].
        + destruct (hext_mc v C RNG FP s c r fb Rb Mb hb g l copy HH0 HC HR TB HM HF HV C512 G29 RG Hlr Hfb C25
                      eq_refl FB1 Ex Lm eq_refl Hc1)
            as (R1 & M1 & MS1 & HP1 & HM1 & HR1 & MF1 & TB1 & D232 & D320 & D512 & K1).
          exists R1, M1, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g).
          split; [exact MS1|]. split; [exact HP1|]. split; [exact HM1|]. split; [exact HR1|]. split; [reflexivity|].
          split; [exact K1|]. split; [exact MF1|]. split; [exact TB1|].
          split; [exact D232|]. split; [exact D320 | exact D512].
        +                                                      
          rewrite EW in Gm.
          pose proof (iexh_nom Mb Rb FA S ZP fb) as W. iaA_feedq W; iaA_feed W. specialize (W H). iaA_feedq W; iaA_feed W.
          specialize (W (ir_have r) (is_length s) copy (ir_bits r) (hba_x hb) (gzh_extra_len g) (gzh_extra_max g)).
          iaA_feedq W; iaA_feed W.
          destruct W as (R1 & MS1 & B19 & B26 & B20 & Fr1). fold Ms in MS1.
          exists R1, Ms, g. split; [exact MS1|].
          split.
          { unfold exP, LFIXcp. repeat match goal with |- _ /\ _ => split end;
              first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XPN" G end ]. }
          split; [exact HMs|]. split; [exact HRs|].
          split; [symmetry; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_g_big s c r copy g l Ex); rewrite EW; exact Gm|].
          split; [apply ZiHdKept.hrel_refl|].
          split; [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MFs))|]. split; [exact TBs|].
          split; [exact C232s|]. split; [exact C320s | exact C512s].
      -                                                      
        cbn [optrA] in Cext.
        pose proof (iexh_noc Mb Rb FA S ZP fb) as W. iaA_feedq W; iaA_feed W. specialize (W H). iaA_feedq W; iaA_feed W.
        specialize (W (ir_have r) (is_length s) copy (ir_bits r)). iaA_feedq W; iaA_feed W.
        destruct W as (R1 & MS1 & B19 & B26 & B20 & Fr1). fold Ms in MS1.
        exists R1, Ms, g. split; [exact MS1|].
        split.
        { unfold exP, LFIXcp. repeat match goal with |- _ /\ _ => split end;
            first [ assumption | (iaA_keepr; assumption) | match goal with |- ?G => idtac "XPC" G end ]. }
        split; [exact HMs|]. split; [exact HRs|].
        split; [symmetry; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_g_none s c r copy g Ex)|].
        split; [apply ZiHdKept.hrel_refl|].
        split; [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MFs))|]. split; [exact TBs|].
        split; [exact C232s|]. split; [exact C320s | exact C512s]. }
    destruct HEADB as (R1 & M1 & g1 & MS1 & HP1 & HM1 & HR1 & Eg1 & K1 & MF1 & TB1 & D232 & D320 & D512).
    rewrite <- Eg1.
    pose proof (hctxA_hrel v RNG hb g g1 M1 HC K1 HR1) as HC1.
    assert (NOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR g g1).
    { rewrite Eg1. split; [exact (exg_extra_none s c r copy g)|].
      split; intros E; [rewrite exg_name in E | rewrite exg_comment in E]; exact E. }
    destruct (ext_join v C RNG FP s c r copy (ir_have r) (ir_bits r) R1 M1 HM1 HX RG TB1 Hck HP1 ltac:(lia)
                D232 D320 D512)
      as (R2 & M2 & MS2 & HU2 & HM2 & MF2 & Hck2 & E232 & E320 & E512 & TB2).
    pose proof HU2 as (HF2 & U23 & U19 & U26 & U29).
    pose proof HF2 as (K2 & K8 & K9 & K18 & K21 & K27 & K24 & K3 & K4 & K1').
    pose proof (hrepA6_mframeA v C RNG hb g1 (ir_put r) (ir_put r) M1 M2 HC1 HR1 ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF2)) as HR2.
    assert (HMF2 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M2)
      by exact (MFRAMEAH_trans v hb g g _ _ _ Mb M1 M2 MF1 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF2))
                  (fun x Hx => Hx)).
    set (sc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1 s c r copy) in *. set (r1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1 r copy).
    set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_s1 s c r copy).
    assert (Esl : is_length sc = is_length s) by (subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1 : s1 = iset_length sc (wrap32 (is_length s - copy))) by (unfold s1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_s1; rewrite Esl; reflexivity).
    assert (Es1l : is_length s1 = wrap32 (is_length s - copy)) by (rewrite Es1; reflexivity).
    assert (Es1w : is_wrap s1 = is_wrap s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s)
      by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
    assert (Es1d : is_head s1 = 0) by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); exact Hhd0).
    assert (Es1c : is_check s1 = is_check sc) by (rewrite Es1; reflexivity).
    assert (SB1 : same_blocksA s s1)
      by (rewrite Es1; subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn; apply wrap32_id; lia).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia)) as RG1.
    pose proof (la_sc _ _ _ HM2) as Sc2.
    pose proof (isl_length _ _ _ _ _ _ _ Sc2) as C92b. cbn [iset_head is_length w_s] in C92b. rewrite Esl in C92b.
    pose proof (la_sh _ _ _ HM2) as (Zs2 & Zz2 & _).
    pose proof (ia_fs v _ M2 488 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C488b. unfold BAD in C488b.
    pose proof (ia_fs v _ M2 504 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C504b.
    rewrite ShadowSym.shadow_of_div in C504b. unfold SHB in C504b.
    pose proof (ia_fs v _ M2 448 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C448b.
    pose proof (ia_fs v _ M2 480 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C480b.
    pose proof (ia_fs v _ M2 520 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C520b.
    pose proof (ia_fs v _ M2 416 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as C416b.
    rewrite ShadowSym.shadow_of_div in C416b. unfold SHB in C416b.
    pose proof (la_nextc _ _ _ HM2) as C536b. cbn [w_r] in C536b.
    pose proof (la_retc _ _ _ HM2) as C264b. cbn [w_r] in C264b.
    pose proof (cell_mod s6a_segs M2 (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264b
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264b'.
    assert (C25b : cell s6a_segs M2 (S + 29) 1 fb).
    { pose proof (isl_flags _ _ _ _ _ _ _ Sc2) as CF2. cbn [iset_head is_flags w_s] in CF2.
      assert (Esf : is_flags sc = is_flags s) by (subst sc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s); reflexivity).
      rewrite Esf in CF2.
      assert (CF32b : cell s6a_segs M2 (S + 28) 4 fl).
      { apply (cell_mod s6a_segs M2 _ 4 (is_flags s)); [exact CF2|]. change (8 * Z.of_nat 4) with 32.
        apply Z.mod_mod. lia. }
      replace (S + 29) with (S + 28 + 1) by lia.
      apply (cell_mod s6a_segs M2 _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32b)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia. }
    assert (W536b : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M2 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM2); lia).
    assert (WS8b : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    assert (WS92b : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M2 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM2); lia).
    pose proof (lmemA_upd_length v (mkW sc c r) M2 (wrap32 (is_length s - copy)) C HM2
                  ltac:(cbn [w_r]; lia)) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3. rewrite <- Es1 in HM3. rewrite <- sw_wrap32 in HM3.
    set (M3 := wbytes M2 (zw (S + 108)) (Z_to_le_bytes 4 (szwrap 32 (is_length s - copy)))) in HM3.
    pose proof (hrepA6_S v C RNG hb g1 M2 (S + 108) (Z_to_le_bytes 4 (szwrap 32 (is_length s - copy))) HC1 HR2 ltac:(lia)
                  ltac:(rewrite length_Z_to_le_bytes'; cbn; lia)) as HR3. fold M3 in HR3.
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M2 M3).
    { unfold M3. apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    assert (HMF3 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M3)
      by exact (MFRAMEAH_trans v hb g g _ _ _ Mb M2 M3 HMF2 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF3))
                  (fun x Hx => Hx)).
    assert (D512c : cell s6a_segs M3 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { unfold M3. apply cell_write_other; [exact E512 | ..]; first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (TB3 : ck_tabs_shz0 M3).
    { apply (ck_tabs_client M2 M3 [(S + 108, 4)]); [| | exact TB2].
      - intros y Hy. exists S, 7176. cbn [in_franges] in Hy. split; [exact AmS | lia].
      - unfold M3. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia
        | (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia) ]. }
    assert (Ex1 : copy + (I0 + ir_next r) = I0 + ir_next r1) by (rewrite E1n; lia).
    rewrite Es1l.
    destruct (Z.eq_dec (is_length s) copy) as [L0|L1].
    -                                                                                                               
      replace (wrap32 (is_length s - copy) =? 0) with true by (rewrite L0, Z.sub_diag; reflexivity). cbn [negb].
      pose proof (iex_upd0 M2 R2 FA S ZP fb) as W. iaA_feedq W; iaA_feed W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_bits r)). assert (Hnx63 : 0 < I0 + ir_next r < 2 ^ 63) by (clear - HI0 I47 Rn Rh Rnh; lia). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). iaA_feed W. clear Hnx63.
      destruct W as (R3 & MS3 & E11 & E17 & E5 & E15 & Fr3).
      fold M3 in MS3. rewrite Ex1 in MS3.
      set (s2 := iset_mode (iset_length s1 0) NAME).
      destruct (ext_tail_mem v C s1 c r r1 M3 HM3 eq_refl eq_refl eq_refl eq_refl ltac:(lia) TB3 D512c)
        as (HM4 & MF4 & TB4 & C5124).
      fold s2 in HM4.
      pose proof (HRtail g1 M3 (I0 + ir_next r1) HC1 HR3) as HR4.
      set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16186))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB)).
          - reflexivity. - reflexivity. - reflexivity. - reflexivity.
          - (cbn [is_mode iset_mode s2]; unfold live_modeA, NAME, SYNC; lia).
          - (cbn [is_mode iset_mode s2]; unfold bk_okA, NAME, LENEXT, DIST; split; intros Y; discriminate Y).
          - (cbn [is_mode iset_mode s2]; unfold NAME, FLAGS; lia). - reflexivity.
          - (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; first [solve [clear - Y; decompose [and] Y; split; assumption] | solve [clear - Y; decompose [and] Y; assumption] | solve [clear - Y; tauto] | tauto]). - lia. }
      assert (HMF4 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M4)
        by exact (MFRAMEAH_trans v hb g g _ _ _ Mb M3 M4 HMF3 (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF4))
                    (fun x Hx => Hx)).
      destruct (TONAME s2 r1 R3 M4 g1 HC1 HR4 eq_refl HM4 C5124 TB4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1h; change (ir_hold r1) with (ir_hold r);
                        change (ir_bits r1) with (ir_bits r); iaA_keepr; repeat split; assumption)
                  ltac:(rewrite Z.shiftr_div_pow2 by lia; iaA_keepr; exact U29) (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; rewrite Es1c; exact Hck2)
                  ltac:(cbn [is_head iset_mode iset_length s2]; exact Es1d)
                  ltac:(cbn [is_length iset_mode iset_length s2]; lia))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS5]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s2 c r1) hb g g1 Mb M4 (harm_NAME (mkW (iset_head s2 H) c r1, g1))
               R5 M5 pc5 HC K1 HR4 ltac:(cbn [w_r]; change (ir_put r1) with (ir_put r); lia)
               ltac:(rewrite nam_put; cbn [fst w_r]; change (ir_put r1) with (ir_put r); lia)
               SB1 HMF4 (CLRSA_noclr hb g g1 M4 NOC) HP5).
      + intros N E. exfalso. exact (nam_kx (mkW (iset_head s2 H) c r1, g1) N E).
      + intros _ _. rewrite Eg1. apply exg_name.
      + intros _ _. rewrite Eg1. apply exg_comment.
    -                                                                                      
      assert (Hnz : wrap32 (is_length s - copy) <> 0) by (rewrite wrap32_id by lia; lia).
      rewrite (proj2 (Z.eqb_neq _ _) Hnz). cbn [negb].
      pose proof (iex_updl M2 R2 FA S ZP fb) as W. iaA_feedq W; iaA_feed W.
      specialize (W (is_length s) copy (I0 + ir_next r) (ir_have r) (ir_bits r) (ir_ret r mod 2 ^ 64)). assert (Hnx63 : 0 < I0 + ir_next r < 2 ^ 63) by (clear - HI0 I47 Rn Rh Rnh; lia). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). iaA_feed W. clear Hnx63.
      destruct W as (R3 & MS3 & E11 & E17 & E5 & E26 & Fr3).
      fold M3 in MS3. rewrite Ex1 in MS3.
      pose proof (lmemA_next v (mkW s1 c r) r1 M3 C HM3 eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HMw.
      cbn [wset_r] in HMw.
      set (Mw := wbytes M3 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (MFw : MFRAMEA v (ir_put r) (ir_put r) M3 Mw)
        by (unfold Mw; apply MFRAMEA_w; [first [solve [clear - EF4 HFA fb s v; lia] | lia] | cbn; first [solve [clear - EF4 HFA fb s v; lia] | lia] | intros y Hy; cbn in Hy; left; first [solve [clear - EF4 FB1 Fa1 Fx1 HFA HH0 HS HZ Hc1 Hcp Hfl Hh0 Hy L1 Rbt copy fb fl r s v y; lia] | lia]]).
      pose proof (hrepA6_mframeA v C RNG hb g1 (ir_put r) (ir_put r) M3 Mw HC1 HR3 ltac:(lia) ltac:(lia) MFw) as HRw.
      exists R3, Mw, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2 | exact MS3]. }
      change (mkW (iset_head s1 H) c r1) with (whd (mkW s1 c r1) H).
      cbn [harm_postA]. rewrite hc_whd0 by (cbn [w_s]; exact Es1d).
      split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s1 c r') Mw -> LMEMA v (mkW s1 c (irset_ret r' (ir_ret r'))) Mw)
                  by (intros [] Y; exact Y);
                exact (Eta r1 HMw)|].
        split; [exact HX1|]. split; [exact SB1|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [rewrite E1h; change (ir_hold r1) with (ir_hold r); change (ir_bits r1) with (ir_bits r);
                iaA_keepr; repeat split; assumption|].
        rewrite E26. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod. }
      split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r);
              exact (MFRAMEAH_trans v hb g g _ _ _ Mb M3 Mw HMF3 (MFRAMEAH_of v hb g _ _ _ _ MFw) (fun x Hx => Hx))|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact HRw | exact (CLRSA_noclr hb g g1 Mw NOC)].
  Qed.
End XH.
End FXG.
