                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                        
                                                                                                                 
                                                                                                                
                                                                                                                 
                                                                                                                 
                                                                     
                                                                                                 
                                                                                                                   
                                                                                                                  
                         
                                                                                                                
                                                                                                                    
                                                              
                                                                                                                 
                                                                                                                    
                                                                                                                
                                                                                                
                                                                                    
                                                                                                         
                                                                                                               
                                      
                                                                                              
                                                                                                                 
                                                                                                                
                                 
                                                                                                                     
                                                                                   
                                                                          
                                                                                                                    
                                                                                                                  
                                 
                                                                                                             
                                                                                                                       
                                                                                                                       
                                                                                                                      
                                                                                                                      
                            
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzNamA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdNamA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdNamA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHcrc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflHdOrd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdComM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdNameM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdCom2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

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

Local Ltac iaA_clr := repeat match goal with H : _ |- _ => clear H end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                                  
Lemma gzh_setn_same : forall g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_name g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) = g.
Proof. intros []; reflexivity. Qed.

Lemma hrel_setn : forall g o, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_name g o).
Proof.
  intros [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] o K. cbn [gzh_set_name gzh_name] in *.
  unfold ZiHdKept.hrel. cbn [gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max].
  split; [apply ZiHdKept.bk_refl|]. split; [| split; [apply ZiHdKept.bk_refl | split; [reflexivity | split; reflexivity]]].
  destruct o as [l'|]; [| exact I]. destruct K as (l & -> & E). exists l. split; [reflexivity | left; exact E].
Qed.

Lemma noclr_setn : forall g o, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g <> None -> o <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_name g o).
Proof.
  intros [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] o K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR. cbn in *.
  split; [intros E; exact E|]. split; [| intros E; exact E].
  intros E. destruct gn as [l|]; [| reflexivity]. exfalso. exact (K ltac:(discriminate) E).
Qed.

                                                                
Lemma CLRSA_nulln : forall hb g M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.obufA M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hba_n hb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.CLRSA hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_name g None) M'.
Proof.
  intros hb [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd] M' B. unfold CLRSA, oclrA.
  cbn [gzh_set_name gzh_extra gzh_name gzh_comment] in *.
  split; [destruct gx; exact I | split; [exact B | destruct gc; exact I]].
Qed.

                                                                              
Lemma com_put : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.hres_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_COMMENT x)))) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (fst x)).
Proof. intros x. exact (InflHdOrd.hkp_COMMENT x). Qed.
Lemma com_kn : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name (snd x) <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.hres_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_COMMENT x))) <> None.
Proof. intros x. exact (InflHdOrd.hkn_n_COMMENT x). Qed.

Section NH.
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

                                            
  Lemma hrepA6_nulln : forall hb g (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + 40)) (Z_to_le_bytes 8 0)) H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_name g None).
  Proof using.
    intros hb g Mb HC HR.
    destruct HC as (_ & Sx & _ & Sc & _).
    destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_set_name] in *.
    destruct HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & Hshz & Ctext & Ctime & Cxfl & Cos & Cext & Cxl & Cxm & Cnm
                    & Cnmm & Ccm & Ccmm & Chcrc & Cdone & Rtime & Rxl & Rxm & Rnmm & Rcmm & Rtext & Rxfl & Ros & Rhcrc
                    & Rdone & Bx & Bn & Bc).
    cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max gzh_comment
         gzh_comm_max gzh_hcrc gzh_done] in *.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    set (M' := wbytes Mb (zw (H + 40)) (Z_to_le_bytes 8 0)).
    assert (HA : agree_out [(H + 40, 8)] Mb M').
    { unfold M'. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
      intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
    assert (Hg : forall x, Mb x <> None -> M' x <> None) by (intros x Hx; unfold M'; apply wbytes_grows, Hx).
    assert (DS : forall a n, a + n <= H + 40 \/ H + 48 <= a -> disj_franges [(H + 40, 8)] a n).
    { intros a n A x Hx Hin. cbn [in_franges] in Hin. lia_h17. }
    assert (DB : forall p o, sep H 80 (match o with Some l => p | None => H end)
                                      (match o with Some l => zlength l | None => 0 end) ->
                 forall x, in_franges [(H + 40, 8)] x -> ~ obuf_inA p o x).
    { intros p [l|] Hs x Hx Hin; cbn [in_franges obuf_inA] in *; [unfold sep in Hs; lia_h17 | exact Hin]. }
    assert (FC : forall y, in_franges [(H + 40, 8)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
    { intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia_h17]. }
    unfold hrepA6. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name gzh_name_max
                         gzh_comment gzh_comm_max gzh_hcrc gzh_done optrA].
    split; [exact Hh0|]. split; [exact Hhal|]. split; [exact Hh80|]. split; [exact Himg|]. split; [exact Ham|].
    split; [intros x Hx; apply Hg, Hmap, Hx|].
    split.
    { apply (shz0_agree s6a_segs [(H + 40, 8)] Mb M' H 80 HA); [| exact Hshz].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (client_not_shadow H 80 H 80 y Ham Ham ltac:(lia_h17) ltac:(lia_h17) Hy). }
    repeat match goal with
           | |- cell _ _ (H + 40) _ _ /\ _ => split; [unfold M'; apply cell_write_same; [lia_h17 | cbn; lia_h17]|]
           | |- cell _ _ _ _ _ /\ _ =>
               split; [eapply (cell_agree_out _ _ Mb M'); [exact HA | apply DS; cbn; lia_h17 | lia_h17 | cbn; lia_h17 | eassumption]|]
           | |- (_ <= _ < _) /\ _ => split; [assumption|]
           end.
    split; [| split; [exact I |]].
    - eapply obufA_agree; [exact Bx | exact HA | exact Hg | exact (DB _ _ Sx) | exact (obuf_shA0_client _ Mb _ _ Bx FC)].
    - eapply obufA_agree; [exact Bc | exact HA | exact Hg | exact (DB _ _ Sc) | exact (obuf_shA0_client _ Mb _ _ Bc FC)].
  Qed.

                                                                                                                   
                                                                             
  Lemma hnam_coreAh : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word)
                             (Mb : word -> option byte) hb g,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s < 2 ^ 32 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) hb g Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_NAME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g)) R' M' pc'.
  Proof using C FP.
    intros s c r Rb Mb hb g HH0 HC HR Hm TB HM C512s HX HF HV G29 RG Hck Hhd0 Hlr.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X.
    destruct X as (Xwrap & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (Hw : 0 <= is_wrap s < 8) by (clear - Xwrap; lia_h17). clear Xwrap.
    assert (NH : is_mode s <> HEAD) by (rewrite Hm; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hm; cbv; discriminate).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_flags _ _ _ _ _ _ _ Sc) as CF. cbn [iset_head is_flags] in CF.
    assert (CF32 : cell s6a_segs Mb (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_flags s)); [exact CF|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia_h17. }
    set (fl := is_flags s mod 2 ^ 32) in CF32.
    assert (Hfl : 0 <= fl < 2 ^ 32) by (apply Z.mod_pos_bound; lia_h17).
    set (fb := (fl / 256) mod 256).
    assert (Hfb : 0 <= fb < 256) by (apply Z.mod_pos_bound; lia_h17).
    assert (C25 : cell s6a_segs Mb (S + 29) 1 fb).
    { replace (S + 29) with (S + 28 + 1) by lia_h17. apply (cell_mod s6a_segs Mb _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia_h17. }
    assert (EF8 : Z.land fb 8 = 0 <-> Z.land (is_flags s) 2048 = 0).
    { rewrite <- (hcA_land_mod32 (is_flags s) 2048) by lia_h17. fold fl.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzCom1.flagb1_bit fl 3 ltac:(lia_h17)). }
    assert (G29' : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia_h17; exact G29).
    assert (C512 : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3))
      by (rewrite <- Z.shiftr_div_pow2 by lia_h17; exact C512s).
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
    rewrite ShadowSym.shadow_of_div in C416. unfold SHB in C416.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia_h17).
    assert (WS108 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia_h17).
    assert (W232 : forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia_h17).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia_h17).
                              
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _).
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
    pose proof HC as (HD & _ & Sns & _ & _ & _ & _ & _ & _ & _ & RH & RHs & _).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia_h17) Hhal ltac:(lia_h17) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (Hput : 0 <= ir_put r <= NO) by lia_h17.
    assert (Hx0 : 0 <= I0 + ir_next r < 2 ^ 64) by lia_h17.
    replace (pca_arm NAME) with inm_A by (vm_compute; reflexivity).
    destruct (Z.eq_dec (Z.land (is_flags s) 2048) 0) as [Fn0|Fn1].
    {                                                                                                         
                                   
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdNameM.harm_NAME_skip_h s c r g H HH0 Fn0).
      pose proof (proj2 EF8 Fn0) as FB0.
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
      assert (DHF : H + 80 <= FA \/ FA + 672 <= H).
      { pose proof (hc_apart H 80 FA sp ltac:(lia_h17) ltac:(lia_h17)
                      (fun x Hx => proj1 (HD x ltac:(left; lia_h17)))) as Y. lia_h17. }
      assert (DHS : H + 80 <= S \/ S + 7176 <= H).
      { exact (hc_apart H 80 S (S + 7176) ltac:(lia_h17) ltac:(lia_h17)
                 (fun x Hx => proj1 (proj2 (proj2 (proj2 (HD x ltac:(left; lia_h17))))))). }
      assert (WH : forall y : word, H + 40 <= bv_unsigned y < H + 48 -> Mb y <> None) by (intros y Hy; apply Hmap; lia_h17).
      pose proof (inm_skiph Mb Rb FA S ZP fb) as W. repeat (feed1 W). specialize (W H (I0 + ir_next r)). repeat (feed1 W).
      destruct W as (R1 & MS1 & B13 & B25 & B15 & Fr1).
      set (Ma := wbytes Mb (zw (H + 40)) (Z_to_le_bytes 8 0)) in MS1.
      set (s1 := iset_mode (iset_length s 0) COMMENT). set (g1 := gzh_set_name g None).
      pose proof (lmemA_hfp v C RNG (mkW s c r) hb g Mb (H + 40) (Z_to_le_bytes 8 0) HM HC HR
                    ltac:(intros x Hx; rewrite length_Z_to_le_bytes' in Hx; cbn in Hx; left; lia_h17)
                    ltac:(intros x Hx; apply Hmap; rewrite length_Z_to_le_bytes' in Hx; cbn in Hx; lia_h17)
                    ltac:(lia_h17) ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17)
                    ltac:(cbn [w_r]; lia_h17)) as HMa.
      fold Ma in HMa.
      assert (TBa : ck_tabs_shz0 Ma).
      { apply (ck_tabs_client Mb Ma [(H + 40, 8)]); [| | exact TB].
        - intros y Hy. exists H, 80. cbn [in_franges] in Hy. split; [exact Ham | lia_h17].
        - unfold Ma. apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
      destruct (nam_tail_mem v C s c r r Ma HMa Hput TBa eq_refl eq_refl eq_refl eq_refl) as (HM1 & MF1 & TB1).
      fold s1 in HM1.
      set (M1 := wbytes (wbytes (wbytes Ma (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16187))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
      assert (HX1 : LXA v (mkW s1 c r)).
      { first [ (hide_disj17; apply (LXA_chg v s c r _ _ _ HX NH NB);
          lazymatch goal with
          | |- live_modeA _ => first [ (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ] ]
          | |- bk_okA _ _ => first [ (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; iaA_clr; split; intros Y; discriminate Y) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ] ]
          | |- _ <> FLAGS => first [ (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ] ]
          | |- _ <= ir_ret ?rr < _ => first [ (match goal with Y0 : LXA _ (mkW _ _ rr) |- _ => pose proof Y0 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; clear - Y; decompose [and] Y; split; assumption end) | (match goal with Y0 : LXA _ (mkW _ _ rr) |- _ => pose proof Y0 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; clear - Y; tauto end) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ] ]
          | |- _ => first [ reflexivity | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia) ] ]
          end) | (apply (LXA_chg v s c r _ _ _ HX NH NB);
          first [ reflexivity | lia_h17
                | (cbn [is_mode iset_mode s1]; unfold live_modeA, COMMENT, SYNC; lia_h17)
                | (cbn [is_mode iset_mode s1]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s1]; unfold COMMENT, FLAGS; lia_h17) ]) ]. }
      pose proof (hctxA_setn v RNG hb g None HC I) as HC1. fold g1 in HC1.
      pose proof (hrepA6_nulln hb g Mb HC HR) as HRa. fold Ma g1 in HRa.
      pose proof (hrepA6_mframeA v C RNG hb g1 (ir_put r) (ir_put r) Ma M1 HC1 HRa ltac:(lia_h17) ltac:(lia_h17)
                    (MFRAMEA_of0 v _ _ _ _ MF1)) as HR1.
      assert (AG1 : agree_out [(H + 40, 8); (S + 108, 4); (S + 8, 4); (FA + 536, 8)] Mb M1).
      { unfold M1, Ma. apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
        - apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
          + apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
            * apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
              intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
            * intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
          + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
        - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
      assert (C512b : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { eapply (cell_agree_out _ _ Mb M1); [exact AG1 | | lia_h17 | lia_h17 | exact C512s].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]]; [| lia_h17 | lia_h17 | lia_h17].
        destruct (HD y ltac:(left; lia_h17)) as (N1 & _). apply N1. lia_h17. }
                                                
      assert (HMF1 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M1).
      { apply (MFRAMEAH_trans v hb g g (ir_put r) (ir_put r) (ir_put r) Mb Ma M1);
          [| exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)) | intros x Hx; exact Hx].
        unfold Ma. apply (mfah_wb v hb g _ Mb Mb); [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ Mb)) | | lia_h17
                                                    | rewrite length_Z_to_le_bytes'; cbn; lia_h17].
        intros x Hx. right. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia_h17. }
      assert (DBn : forall x, H <= x < H + 80 -> ~ obuf_inA (hba_n hb) (gzh_name g) x).
      { intros x Hx Hin. revert Sns Hin. destruct (gzh_name g) as [l|]; cbn [obuf_inA]; [unfold sep; lia_h17 | intros _ []]. }
      assert (Bn1 : obufA M1 (hba_n hb) (gzh_name g)).
      { pose proof (hrepA6_obufs Mb H hb g HR) as (_ & Bn & _).
        apply (obufA_agree [(H + 40, 8); (S + 108, 4); (S + 8, 4); (FA + 536, 8)] Mb M1 _ _ Bn AG1
                 (fun x Hx => wbytes_grows _ _ _ x (wbytes_grows _ _ _ x (wbytes_grows _ _ _ x (wbytes_grows _ _ _ x Hx))))).
        - intros y Hy Hin. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[Hy|[Hy|[]]]]].
          + exact (DBn y ltac:(lia_h17) Hin).
          + destruct (HD y (obufA_n_hfp H hb g y Hin)) as (_ & _ & _ & N4 & _). apply N4. lia_h17.
          + destruct (HD y (obufA_n_hfp H hb g y Hin)) as (_ & _ & _ & N4 & _). apply N4. lia_h17.
          + destruct (HD y (obufA_n_hfp H hb g y Hin)) as (N1 & _). apply N1. lia_h17.
        - apply (obuf_shA0_client _ Mb _ _ Bn). intros y Hy. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[Hy|[Hy|[]]]]].
          + exists H, 80. split; [exact Ham | lia_h17].
          + exists S, 7176. split; [exact AmS | lia_h17].
          + exists S, 7176. split; [exact AmS | lia_h17].
          + exists FA, 672. split; [exact AmF | lia_h17]. }
      destruct (hcom_coreAh v C RNG FP s1 c r R1 M1 hb g1 HH0 HC1 HR1 eq_refl TB1 HM1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; first [assumption | exact B15])
                  ltac:(unfold LVARSA; cbn [w_r]; iaA_keepr; repeat split; assumption)
                  C512b ltac:(iaA_keepr; exact G29) RG Hck Hhd0 ltac:(cbn [is_length iset_mode iset_length s1]; lia_h17))
        as (R2 & M2 & pc2 & MS2 & HP2).
      exists R2, M2, pc2. split.
      { replace inm_H with (pca_arm COMMENT) in MS1 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1 | exact MS2]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s1 c r) hb g g1 Mb M1
               (harm_COMMENT (mkW (iset_head s1 H) c r, g1)) R2 M2 pc2 HC (hrel_setn g None I) HR1
               ltac:(cbn [w_r]; lia_h17) ltac:(rewrite com_put; cbn [fst w_r]; lia_h17)
               ltac:(split; [reflexivity | split; reflexivity]) HMF1 (CLRSA_nulln hb g M1 Bn1) HP2).
      - intros _ _. unfold g1. destruct g; reflexivity.
      - intros N _. exfalso. apply N. unfold g1. destruct g; reflexivity.
      - intros _ _. unfold g1. destruct g; reflexivity. }
    pose proof (fun E => Fn1 (proj1 EF8 E)) as FB1.
    pose proof (la_retc _ _ _ HM) as C264. cbn [w_r] in C264.
    pose proof (cell_mod s6a_segs Mb (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia_h17)) as C264'.
    assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia_h17).
    destruct (Z.eq_dec (ir_have r) 0) as [Hh0'|Hh1].
    {                                                                                                               
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdNameM.harm_NAME_dry_h s c r g H Fn1 Hh0').
      assert (G17 : getr Rb 17 = zw 0) by (rewrite V17, Hh0'; reflexivity).
      pose proof (inm_dry Mb Rb FA S ZP fb) as W. repeat (feed1 W). specialize (W (ir_ret r mod 2 ^ 64)).
      repeat (feed1 W). destruct W as (R1 & MS1 & B26 & Fr1).
      set (M1 := wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 0)) in MS1.
      pose proof (lmemA_tmp v C (mkW s c r) Mb 232 0 HM ltac:(lia_h17) ltac:(lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1.
      fold M1 in HM1.
      exists R1, M1, pca_leave. split; [exact MS1|].
      refine (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r)) Mb R1 M1 pca_leave HC Hhd0
                ltac:(cbn [w_r]; lia_h17) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd2.ares_w w_r]; lia_h17) HR _).
      cbn [arm_postA]. split; [reflexivity|].
      split.
      - unfold loop_postA.
        split; [exists (ir_ret r); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') M1 -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) M1)
                  by (intros [] Kq; exact Kq);
                exact (Eta r HM1)|].
        split; [exact HX|]. split; [apply sbA_refl|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [iaA_keepr; repeat split; assumption|].
        rewrite B26. apply zw_neg_mod.
      - cbn [w_r]. apply MFRAMEA_of0. unfold M1.
        apply (mfa0_F v C); [apply mfa0_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17]. }
                                                     
    destruct (scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_name g) (gzh_name_max g))
      as [[[copy len] len'] buf'] eqn:Esc.
    assert (Kbuf : gzh_name g <> None -> buf' <> None).
    { intros Hn. pose proof (InflHdOrd.scan_store_some (ic_input c) (ir_next r) (ir_have r) true (is_length s)
                               (gzh_name g) (gzh_name_max g) Hn) as Y. rewrite Esc in Y. exact Y. }
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdNameM.harm_NAME_scan_h s c r g H HH0 copy len len' buf' Fn1 Hh1 Esc).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.scan_store_ss in Esc.
    pose proof (inm_entry Mb Rb FA S ZP fb) as W. repeat (feed1 W).
    specialize (W (I0 + ir_next r) (ir_have r) (ir_bits r)).
    repeat (feed1 W). destruct W as (R1 & MS1 & E11 & E25 & E20 & E19 & E26 & E14 & E13 & Fr1).
    set (M1 := wbytes (wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 (ir_have r)))
                      (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r) Mb 232 (ir_have r) HM ltac:(lia_h17) ltac:(lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r) _ 320 (ir_bits r) HM1a ltac:(lia_h17) ltac:(lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1.
    fold M1 in HM1.
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client Mb M1 [(FA + 232, 8); (FA + 320, 8)]); [| | exact TB].
      - intros y Hy. exists FA, 672. cbn [in_franges] in Hy. split; [exact AmF | lia_h17].
      - unfold M1. apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
        + apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
          intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
        + intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
    assert (C320 : cell s6a_segs M1 (FA + 320) 8 (ir_bits r))
      by (unfold M1; apply cell_write_same; [lia_h17 | cbn; lia_h17]).
    assert (C232 : cell s6a_segs M1 (FA + 232) 8 (ir_have r)).
    { unfold M1. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | ..];
        lazymatch goal with | |- context [length (Z_to_le_bytes _ _)] => first [(rewrite length_Z_to_le_bytes'; cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] | |- _ => first [(iaA_keepr; lia_h17) | (cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] end. }
    assert (C512a : cell s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { unfold M1. apply cell_write_other; [apply cell_write_other; [exact C512 | ..] | ..];
        lazymatch goal with | |- context [length (Z_to_le_bytes _ _)] => first [(rewrite length_Z_to_le_bytes'; cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] | |- _ => first [(iaA_keepr; lia_h17) | (cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] end. }
    assert (HL1 : cmL v r 0 R1).
    { unfold cmL, cmA, LFIXcp. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (rewrite E25; f_equal; lia_h17) | (rewrite E11; f_equal; lia_h17)
              | match goal with |- ?G => idtac "HL1" G end ]. }
    assert (MF1 : MFRAMEA v (ir_put r) (ir_put r) Mb M1).
    { apply MFRAMEA_of0. unfold M1.
      apply (mfa0_F v C); [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17].
      apply (mfa0_F v C); [apply mfa0_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17]. }
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia_h17) ltac:(lia_h17) MF1) as HR1.
    assert (HI1 : cmhIn v s c r hb g Mb (is_length s) (gzh_name g) M1).
    { split; [rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.iset_length_same; exact HM1|].
      split; [rewrite gzh_setn_same; exact HR1|].
      split; [exact (MFRAMEAH_of v hb g _ _ _ _ MF1)|].
      split; [apply hbuf_kept_refl|]. split; [exact Hlr|].
      split; [exact TB1 | exact C512a]. }
    destruct (cmhn_loop v C RNG FP (Z.to_nat (ir_have r)) s c r 0 0 (is_length s) (gzh_name g) hb g R1 Mb M1
                copy len len' buf' HH0 HC RG ltac:(lia_h17) ltac:(lia_h17) HL1 HI1 ltac:(rewrite Z.sub_0_r; exact Esc))
      as (R2 & M2 & MS2 & HA2 & H22 & HI2 & FK2 & Hcp & Hln).
    destruct HI2 as (HM2 & HR2 & HMF2 & KB2 & Hlr2 & TB2 & C512b).
                                                                                              
    pose proof (FK2 232 _ ltac:(lia_h17) ltac:(lia_h17) C232) as C232b.
    pose proof (FK2 320 _ ltac:(lia_h17) ltac:(lia_h17) C320) as C320b.
    set (s' := iset_length s len') in *.
    destruct (nam_join v C RNG FP s' c r copy len (ir_have r) (ir_bits r) R2 M2 HM2 HX RG TB2 Hck HA2 H22 ltac:(lia_h17) Hln
                C512b C232b C320b)
      as (R3 & M3 & MS3 & HJ3 & HM3 & MF3 & Hck3 & D232 & D320 & D512 & TB3).
    set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1 s' c r copy) in *. set (r1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1 r copy).
    set (g2 := gzh_set_name g buf') in *.
    assert (Es1w : is_wrap s1 = is_wrap s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1b : is_wbits s1 = is_wbits s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1f : is_flags s1 = is_flags s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1m : is_mode s1 = is_mode s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1h : is_havedict s1 = is_havedict s)
      by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1k : is_back s1 = is_back s) by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); reflexivity).
    assert (Es1d : is_head s1 = 0)
      by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1; destruct (hcrc_on s'); exact Hhd0).
    assert (SB1 : same_blocksA s s1)
      by (subst s1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_s1, same_blocksA; destruct (hcrc_on s'); (split; [reflexivity | split; reflexivity])).
    assert (E1h : ir_have r1 = ir_have r - copy) by (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn; apply wrap32_id; lia_h17).
    assert (E1n : ir_next r1 = ir_next r + copy) by reflexivity.
    pose proof (rga_cm_r1 v C s c r copy RG ltac:(lia_h17)) as RG1.
    pose proof HJ3 as (HF3 & J23 & J25 & J19 & J26 & J20 & J29 & J22).
    pose proof HF3 as (K2 & K8 & K9 & K18 & K21 & K27 & K24 & K3 & K4 & K1).
    assert (J25' : getr R3 25 = zw (I0 + ir_next r1)) by (rewrite J25; f_equal; rewrite E1n; lia_h17).
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ M3 488 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C488c. unfold BAD in C488c.
    pose proof (ia_fs v _ M3 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480c.
    pose proof (ia_fs v _ M3 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C448c.
    pose proof (ia_fs v _ M3 520 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C520c.
    pose proof (ia_fs v _ M3 504 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C504c.
    rewrite ShadowSym.shadow_of_div in C504c. unfold SHB in C504c.
    pose proof (ia_fs v _ M3 416 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C416c.
    rewrite ShadowSym.shadow_of_div in C416c. unfold SHB in C416c.
    pose proof (la_retc _ _ _ HM3) as C264c. cbn [w_r] in C264c.
    pose proof (cell_mod s6a_segs M3 (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264c
                  ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia_h17)) as C264c'.
    assert (C25c : cell s6a_segs M3 (S + 29) 1 fb).
    { assert (CFc : cell s6a_segs M3 (S + 28) 4 (is_flags s)).
      { rewrite <- Es1f. exact (isl_flags _ _ _ _ _ _ _ (la_sc _ _ _ HM3)). }
      assert (CF32c : cell s6a_segs M3 (S + 28) 4 fl).
      { apply (cell_mod s6a_segs M3 _ 4 (is_flags s)); [exact CFc|]. change (8 * Z.of_nat 4) with 32. unfold fl.
        apply Z.mod_mod. lia_h17. }
      replace (S + 29) with (S + 28 + 1) by lia_h17. apply (cell_mod s6a_segs M3 _ 1 (fl / 256)); [exact (cell_b1A _ _ _ CF32c)|].
      change (2 ^ (8 * Z.of_nat 1)) with 256. unfold fb. apply Z.mod_mod. lia_h17. }
    assert (WS8c : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia_h17).
    assert (WS108c : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M3 y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM3); lia_h17).
    assert (W536c : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M3 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM3); lia_h17).
                                                                    
    pose proof (hctxA_setn v RNG hb g buf' HC KB2) as HC2. fold g2 in HC2.
    pose proof (hrepA6_mframeA v C RNG hb g2 (ir_put r) (ir_put r) M2 M3 HC2 HR2 ltac:(lia_h17) ltac:(lia_h17)
                  (MFRAMEA_of0 v _ _ _ _ MF3)) as HR3.
    assert (HMF3 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M3)
      by exact (MFRAMEAH_trans v hb g g _ _ _ Mb M2 M3 HMF2
                  (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF3)) (fun x Hx => Hx)).
    pose proof (noclr_setn g buf' Kbuf) as NOC. fold g2 in NOC.
    assert (HX1 : LXA v (mkW s1 c r1)).
    { apply (LXA_chg v s c r s1 c r1 HX NH NB); first [ exact Es1w | exact Es1b | exact Es1f | exact Es1h
        | (rewrite Es1m; unfold live_modeA; rewrite Hm; cbv; discriminate)
        | (rewrite Es1m, Es1k; unfold bk_okA; rewrite Hm; split; intros Y; discriminate Y)
        | (rewrite Es1m, Hm; cbv; discriminate) | reflexivity | lia_h17
        | (unfold r1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzComM.cm_r1; cbn [ir_ret irset_next irset_have]; lia_h17) ]. }
    assert (Hxn : 0 <= I0 + ir_next r1 < 2 ^ 64) by (rewrite E1n; lia_h17).
    assert (Hbt : 0 <= ir_bits r < 2 ^ 64) by lia_h17.
    destruct (Z.eq_dec len 0) as [L0|L1].
    -                                                                                                                 
      subst len. cbn [Z.eqb negb].
      pose proof (inm_fin0 M3 R3 FA S ZP fb) as W. repeat (feed1 W).
      specialize (W (I0 + ir_next r) copy (I0 + ir_next r1) (ir_have r) (ir_bits r)). repeat (feed1 W).
      destruct W as (R4 & MS4 & D17 & D15 & D5 & Fr4).
      set (s2 := iset_mode (iset_length s1 0) COMMENT).
      destruct (nam_tail_mem v C s1 c r r1 M3 HM3 Hput TB3 eq_refl eq_refl eq_refl eq_refl) as (HM4 & MF4 & TB4).
      fold s2 in HM4.
      set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 108)) (Z_to_le_bytes 4 0)) (zw (S + 8)) (Z_to_le_bytes 4 16187))
                        (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HX2 : LXA v (mkW s2 c r1)).
      { first [ (hide_disj17; apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          lazymatch goal with
          | |- live_modeA _ => first [ (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- bk_okA _ _ => first [ (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; iaA_clr; split; intros Y; discriminate Y) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ <> FLAGS => first [ (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; iaA_clr; lia) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ <= ir_ret ?rr < _ => first [ (match goal with Y0 : LXA _ (mkW _ _ rr) |- _ => pose proof Y0 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; clear - Y; decompose [and] Y; split; assumption end) | (match goal with Y0 : LXA _ (mkW _ _ rr) |- _ => pose proof Y0 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; clear - Y; tauto end) | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          | |- _ => first [ reflexivity | first [ reflexivity | lia
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ] ]
          end) | (apply (LXA_chg v s1 c r1 _ _ _ HX1 ltac:(rewrite Es1m; exact NH) ltac:(rewrite Es1m; exact NB));
          first [ reflexivity | lia_h17
                | (cbn [is_mode iset_mode s2]; unfold live_modeA, COMMENT, SYNC; lia_h17)
                | (cbn [is_mode iset_mode s2]; unfold bk_okA, COMMENT, LENEXT, DIST; split; intros Y; discriminate Y)
                | (cbn [is_mode iset_mode s2]; unfold COMMENT, FLAGS; lia_h17)
                | (pose proof HX1 as Y; unfold LXA in Y; cbn [w_s w_c w_r] in Y; tauto) ]) ]. }
      pose proof (hrepA6_mframeA v C RNG hb g2 (ir_put r) (ir_put r) M3 M4 HC2 HR3 ltac:(lia_h17) ltac:(lia_h17)
                    (MFRAMEA_of0 v _ _ _ _ MF4)) as HR4.
      assert (HMF4 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M4).
      { apply (MFRAMEAH_trans v hb g g _ _ _ Mb M3 M4 HMF3); [| intros x Hx; exact Hx].
        exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF4)). }
      assert (C512d : cell s6a_segs M4 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { rewrite Z.shiftr_div_pow2 by lia_h17. unfold M4.
        apply cell_write_other; [apply cell_write_other; [apply cell_write_other; [exact D512 | ..] | ..] | ..];
          lazymatch goal with | |- context [length (Z_to_le_bytes _ _)] => first [(rewrite length_Z_to_le_bytes'; cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] | |- _ => first [(iaA_keepr; lia_h17) | (cbn; iaA_keepr; lia_h17) | first [lia_h17 | (rewrite length_Z_to_le_bytes'; cbn; lia_h17) | cbn; lia_h17]] end. }
      destruct (hcom_coreAh v C RNG FP s2 c r1 R4 M4 hb g2 HH0 HC2 HR4 eq_refl TB4 HM4 HX2
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; first [assumption | exact D15])
                  ltac:(unfold LVARSA; cbn [w_r]; rewrite E1h; repeat split;
                        first [exact D17 | exact D5 | (iaA_keepr; exact J23)])
                  C512d ltac:(iaA_keepr; rewrite J29, Z.shiftr_div_pow2 by lia_h17; reflexivity) (RG1 s2)
                  ltac:(cbn [is_check iset_mode iset_length s2]; exact Hck3)
                  ltac:(cbn [is_head iset_mode iset_length s2]; exact Es1d)
                  ltac:(cbn [is_length iset_mode iset_length s2]; lia_h17))
        as (R5 & M5 & pc5 & MS5 & HP5).
      exists R5, M5, pc5. split.
      { replace inm_H with (pca_arm COMMENT) in MS4 by (vm_compute; reflexivity).
        eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3|].
        eapply mstepsF_trans; [exact MS4 | exact MS5]. }
      apply (harm_postA_chain v C RNG (mkW s c r) (mkW s2 c r1) hb g g2 Mb M4
               (harm_COMMENT (mkW (iset_head s2 H) c r1, g2)) R5 M5 pc5 HC (hrel_setn g buf' KB2) HR4
               ltac:(cbn [w_r]; change (ir_put r1) with (ir_put r); lia_h17)
               ltac:(rewrite com_put; cbn [fst w_r]; change (ir_put r1) with (ir_put r); lia_h17)
               SB1 HMF4 (CLRSA_noclr hb g g2 M4 NOC) HP5).
      + intros _ _. unfold g2. destruct g; reflexivity.
      + intros N E. exfalso. exact (com_kn (mkW (iset_head s2 H) c r1, g2) N E).
      + intros _ _. unfold g2. destruct g; reflexivity.
    -                                                                                  
      rewrite (proj2 (Z.eqb_neq _ _) L1). cbn [negb].
      pose proof (inm_finl M3 R3 FA S ZP fb) as W. repeat (feed1 W).
      specialize (W (I0 + ir_next r) copy (I0 + ir_next r1) (ir_have r) len (ir_bits r) (ir_ret r mod 2 ^ 64)).
      repeat (feed1 W). destruct W as (R4 & MS4 & D17 & D26 & D5 & Fr4).
      set (M4 := wbytes M3 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HM4 : LMEMA v (mkW s1 c r1) M4).
      { exact (lmemA_next v (mkW s1 c r) r1 M3 C HM3 eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia_h17)). }
      assert (MF34 : MFRAMEA v (ir_put r) (ir_put r) M3 M4).
      { apply MFRAMEA_of0. unfold M4.
        apply (mfa0_F v C); [apply mfa0_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17]. }
      pose proof (hrepA6_mframeA v C RNG hb g2 (ir_put r) (ir_put r) M3 M4 HC2 HR3 ltac:(lia_h17) ltac:(lia_h17) MF34) as HR4.
      assert (HMF4 : MFRAMEAH v hb g (ir_put r) (ir_put r) Mb M4)
        by exact (MFRAMEAH_trans v hb g g _ _ _ Mb M3 M4 HMF3 (MFRAMEAH_of v hb g _ _ _ _ MF34) (fun x Hx => Hx)).
      exists R4, M4, pca_leave. split.
      { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|]. eapply mstepsF_trans; [exact MS3 | exact MS4]. }
      cbn [harm_postA]. rewrite hc_whd0 by (cbn [w_s]; exact Es1d).
      split; [reflexivity|].
      split.
      { unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s1 c r') M4 -> LMEMA v (mkW s1 c (irset_ret r' (ir_ret r'))) M4)
                  by (intros [] Kq; exact Kq);
                exact (Eta r1 HM4)|].
        split; [exact HX1|]. split; [exact SB1|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]. cbn [w_r].
        split; [iaA_keepr; repeat split; assumption|].
        split; [rewrite E1h; repeat split; first [exact D17 | exact D5 | (iaA_keepr; exact J23)]|].
        rewrite D26. change (ir_ret r1) with (ir_ret r). apply zw_neg_mod. }
      split; [unfold whd; cbn [w_r]; change (ir_put r1) with (ir_put r); exact HMF4|].
      split; [unfold whd; cbn [w_s]; apply is_head_set|].
      split; [exact HR4 | exact (CLRSA_noclr hb g g2 M4 NOC)].
  Qed.
End NH.

Lemma dispatch_h_NAME : forall flush s c r g H, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) H, g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_NAME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with NAME by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

                                                                                                                  
Theorem harm_NAME_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.NAME.
Proof.
  intros v RNG w Rb Mb hb g TB C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_NAME (ca_flush v) s c r g (ca_hd v) Hm).
  destruct HE as (HM & HX & (HF & HV & _) & C512s & H29).
                                                                                                 
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (InflA_LlLib.RGA_of_pinvc v _ HP N4) as RG. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hnam_coreAh v C RNG FP s c r Rb Mb hb g HH0 HC HR Hm TB HM C512s HX HF HV H29 RG
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHcrc3.hc_sr_check s SR) Hhd0 (hc_sr_length_hA s SR)).
Qed.
End FXG.
