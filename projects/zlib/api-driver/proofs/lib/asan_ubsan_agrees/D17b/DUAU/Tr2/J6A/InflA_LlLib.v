                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                            
                                                                                                                               
                                                                                
                                                                                                                   
                                                                   
                                                                                                             
                              
                                                                                                             
                                
                                                                                                                                             
                                                                                                          
                                                                                                                                                                                                    
                                                                                                             
                                                                                                              
                                                                                                         
                                                                                                       
                                                                                                           
                                                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Lb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import InflA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cells_ext : forall segs (M : word -> option byte) P st (w : nat) n f g,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs M P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs M P st w n g.
Proof. intros segs M P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

Lemma shiftr_lt : forall h b c, 0 <= c <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h c < 2 ^ (b - c).
Proof.
  intros h b c Hc Hh. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 c ltac:(lia) ltac:(lia)).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  rewrite <- Z.pow_add_r by lia. replace (c + (b - c)) with b by lia. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Sto.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).


                                                          
  Lemma mfa0_S : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A5. lia.
  Qed.

                                                                                  
  Lemma mfa0_F : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> FA <= a -> a + Z.of_nat (length bs) <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    unfold IA_SAVE in *.
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A1. lia.
  Qed.

  Lemma mfa0_trans : forall p M0 M1 M2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M1 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M2.
  Proof using.
    intros p M0 M1 M2 (Hp & G1 & E1) (_ & G2 & E2). split; [exact Hp|]. split; [intros x Hx; apply G2, G1, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite (E2 x A1 A2 A3 A4 A5 A6 A7). exact (E1 x A1 A2 A3 A4 A5 A6 A7).
  Qed.

  Lemma mfa0_refl : forall p M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M M.
  Proof using. intros p M. split; [lia|]. split; [intros x Hx; exact Hx | intros; reflexivity]. Qed.

                                                       
  Lemma mfa0_Z : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> ZP <= a -> a + Z.of_nat (length bs) <= ZP + 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A6. lia.
  Qed.
End Sto.

Section Go.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).


                                                                                                             
  Lemma RGA_of_pinvc : forall w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 w -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w.
  Proof using.
    intros w P N4. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
    destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & Rb
                    & Rho & Rin & _).
    unfold RGA. cbv zeta.
    refine (conj N4 (conj Rh (conj Rnh (conj Rb (conj Rho (conj _ (conj _ Rin))))))); lia.
  Qed.

                                                    
  Lemma res_put_of_apostc : forall w res, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.apostc NI NO WN TOT0 w res -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR8a.res_put_le NO res.
  Proof using.
    assert (K : forall w, LRNGq NI NO WN TOT0 w -> ir_put (w_r w) <= NO).
    { intros w LR. unfold LRNGq in LR. cbv zeta in LR.
      repeat match goal with H : _ /\ _ |- _ => destruct H end. lia. }
    intros w res H. destruct res as [u w'|w'|rc w']; cbn [apostc res_put_le] in *.
    - destruct H as ((_ & LR & _) & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
    - destruct H as (LR & _). exact (K w' LR).
  Qed.

End Go.

Section End.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v ->
                    HPv M'.
  Hypothesis ITC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v HPv RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
                                                                                 
  Local Ltac wo :=
    repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | zg | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg
                                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg]);
    first [assumption | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; [lia | zg]].

                                                                      
  Lemma cell_frame : forall (M M' : word -> option byte) (a : Z) (n : nat) (y : Z),
    (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x) -> FA <= a -> a + Z.of_nat n <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a n y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' a n y.
  Proof using C.
    intros M M' a n y HK H1 H2 Hc. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    apply (cell_agree_out s6a_segs [(0, FA); (sp, 2 ^ 64)] M M' a n y); [| | lia | lia | exact Hc].
    - intros x Hx. apply HK. pose proof (bv_unsigned_in_range _ x) as Hb.
      change (bv_modulus 64) with (2 ^ 64) in Hb. cbn [in_franges] in Hx. lia.
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
  Qed.

                                 
  Lemma itc_at : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (R : bvmap 5 word) (ty : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codetype) (lo codes nx bits pb : Z)
                        (ra : word) (t : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr * Z * Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
    t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) lo codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) nx bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> HPv M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) = 320 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) = 1444 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) = 288 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.ARRB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + 2 * lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw codes ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 160) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra ->
    (pb = S + 136 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = bits \/ pb = S + 140 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = bits) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = nx ->
    0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
    (forall s, 0 <= s < codes -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (lo + s) <= 15) ->
    (ty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (lo + s) <= 7)) ->
    (ty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS -> codes <= 32) ->
    (ty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS -> codes <= 286) ->                                                 
    1 <= bits <= 15 -> 0 <= nx -> nx + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InftreesCoverage.it_room ty <= 1444 ->
    exists R' M',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ra M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = -1)
      /\ (forall rg : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in rg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.it_clob_ia = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' rg = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R rg)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.it_state (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (pb =? S + 136) t)) M'
      /\ HPv M'
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 0 ->
          1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits t <= 15 /\ nx + 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table t <= nx + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InftreesCoverage.it_room ty)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl t) = 1444 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work t) = 288
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.ARRB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl t)
      /\ (forall x : word, M x <> None -> M' x <> None)
      /\ (forall x : word, FA <= bv_unsigned x < sp -> M' x = M x)
      /\ (forall x : word, ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_SCR v) (bv_unsigned x) -> ~ (CS <= bv_unsigned x < CSP)
            -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CS <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz CS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK))
            -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x)
                                                               
         /\ (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.keepA v (bv_unsigned x)
               -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] (bv_unsigned x) -> M' x = M x).
  Proof using ITC.
    intros w M R ty lo codes nx bits pb ra t Et. subst t. intros.
                                                                                                                     
    apply (ITC w M R ty lo codes nx bits pb ra); assumption.
  Qed.

                                                                                                                    
                                              
  Lemma bad_head : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NI ->
    HPv M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt w) R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 w R M HM HX HF G17 G23 G5 Hm Hput Hnx HP MF SB.
    destruct (ia_head_entry0 v C RNG w R M FP HM HX HF G17 G23 G5 ltac:(rewrite Hm; unfold HEAD, BAD, MEM; lia)
                Hput Hnx) as (R' & M' & MS & HE & MF0).
    rewrite Hm in MS. exists R', M'. split; [exact MS|].
    split; [cbn [arm_postA]; split; [rewrite Hm; reflexivity|]; split; [exact HE|];
            split; [exact SB | exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF0))]|].
    exact (HPmf _ _ _ _ HP MF0 ltac:(lia) ltac:(lia)).
  Qed.
End End.
End FXG.
