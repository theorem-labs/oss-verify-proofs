                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                            
                                                                                                                               
                                                                                
                                                                                                                 
                                                                                                         
                                              
                                                                                                          
                                                                                                          
                                                                                                             
                                                            
                                                                                                                  
                                                                                                                  
                                                                                                                
                                                                                                              
                                                           
                                                                                                                 
                                                                   
                                                                                                                                                                                                    
                                                                                                          
                                                                                                                    
                                                                                                                   
                                                                                                               
                                                                                                                  
                                                                                                           
                                                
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Lb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import InflA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section R16.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                      
  Lemma LXA_badw : forall w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.badw w).
  Proof using.
    intros w H. unfold LXA, badw in *.
    cbn [wset_s wset_c w_s w_c w_r iset_mode icset_msg is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg] in *.
    destruct H as (H1 & (H2 & H3) & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    split; [exact H1|].
    split; [split; [destruct H2 as [(X1 & _)|X]; [left; split; [exact X1 | right; reflexivity] | right; exact X]
                   | exact H3]|].
    split; [unfold live_modeA, BAD, SYNC; lia|].
    split; [destruct H5 as [X|[(X1 & _ & X3)|[X|X]]];
              [left; exact X | right; left; split; [exact X1 | split; [right; reflexivity | exact X3]]
              | right; right; left; exact X | right; right; right; exact X]|].
    split; [exact H6|]. split; [exact H7|]. split; [unfold MSG_invalid_bit_length_repeat; lia|]. split; [exact H9|].
    split; [unfold bk_okA, BAD, LENEXT, DIST; split; intros X; discriminate X | unfold BAD, FLAGS; intros X; discriminate X].
  Qed.

                                                                                
  Definition run_postA (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R' : bvmap 5 word) (M' : word -> option byte)
    : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v w' R' M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) M0 M'.

                                                                                                                   
                                                                                                              
                                                                                        
  Definition iclf (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte)
             (len copy : Z) : Prop :=
    let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w in let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.LMEMAn v w M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.clkeep w0 w /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXc v R
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 152) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 ((S + 148) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw copy /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A.InflA_ClMa.ia_clinv s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s
    /\ 3 <= copy <= 138 /\ 0 <= len <= 15.

                                                       
  Lemma mfa0_Z : forall p M0 M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 M -> ZP <= a -> a + Z.of_nat (length bs) <= ZP + 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v p p M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros p M0 M a bs (Hp & HG & HE) H1 H2. pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    split; [exact Hp|]. split; [intros x Hx; apply wbytes_grows, HG, Hx|].
    intros x A1 A2 A3 A4 A5 A6 A7. rewrite wbytes_inside; [exact (HE x A1 A2 A3 A4 A5 A6 A7) | lia | lia |].
    intros Hx. apply A6. lia.
  Qed.

                                                                                                                   
                                                                                                                   
  Lemma cl_bad_exit : forall (fill : bool) (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word)
                             (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.LMEMAn v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.clkeep w0 w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXc v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if fill then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl5a.icl_BF else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl5a.icl_X16)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ run_postA w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.badw w) R' M'.
  Proof using C FP.
    intros fill w0 M0 w R M HMn MF HX RG KP HF G23 C320 G26 G28.
    destruct (lmemAn_N v w M HMn) as (n0 & HM0).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF5 : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM0) as (Zs & Zz & _).
    pose proof (ia_fs v _ M 224 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ M 504 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C504.
    pose proof (ia_fs v _ M 480 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ M 488 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fs v _ M 408 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM0); lia).
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM0); lia).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM0); lia).
    assert (HFK : 0 <= ca_FK v < 2 ^ 64) by (pose proof (ia_FK v C); lia).
    assert (Hhv : 0 <= ir_have (w_r w) < 2 ^ 64) by lia.
    assert (Hbits : 0 <= ir_bits (w_r w) < 2 ^ 64) by lia.
    assert (Hx : 0 <= I0 + ir_next (w_r w) < 2 ^ 64) by lia.
    assert (EX : exists R1, mstepsF s6a_segs RNG (mkst R (zw (if fill then icl_BF else icl_X16)) M s6a_rom)
                              (mkst R1 (zw pca_disp) (ia_bad_rep_mem M FA S ZP (I0 + ir_next (w_r w))) s6a_rom)
                 /\ getr R1 1 = zw (ca_FK v) /\ getr R1 5 = zw (ir_bits (w_r w)) /\ getr R1 17 = zw (ir_have (w_r w))
                 /\ getr R1 15 = zw (S + 8)
                 /\ (forall q, reg_in q [1; 5; 10; 11; 15; 17]%bv = false -> getr R1 q = getr R q)).
    { destruct fill.
      - pose proof (ia_bad_fill M R FA S ZP (ca_FK v) (ir_have (w_r w)) (ir_bits (w_r w)) (I0 + ir_next (w_r w)) RNG)
          as W. iaA_feedq W. exact W.
      - pose proof (ia_bad_r16 M R FA S ZP (ca_FK v) (ir_have (w_r w)) (ir_bits (w_r w)) (I0 + ir_next (w_r w)) RNG)
          as W. iaA_feedq W. exact W. }
    destruct EX as (R1 & MS1 & R1_1 & R1_5 & R1_17 & R1_15 & FR1).
    unfold ia_bad_rep_mem in MS1.
    pose proof (lmemA_bad3 v C w M MSG_invalid_bit_length_repeat AddrAU.d_inflate____str__10 HMn Rput
                  ltac:(right; vm_compute; left; reflexivity)) as HM1.
    destruct (ia_head_entry0 v C RNG (badw w) R1 _ FP HM1 (LXA_badw w HX)
                ltac:(unfold LFIXA; rewrite R1_15, R1_1; iaA_keepr; repeat split; assumption)
                ltac:(exact R1_17) ltac:(iaA_keepr; exact G23) ltac:(exact R1_5)
                ltac:(cbn; unfold HEAD, BAD, MEM; lia) Rput ltac:(cbn; lia))
      as (R2 & M2 & MS2 & HE & MF2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    split; [exact HE|]. split; [exact K6|].
    rewrite <- K1.
    assert (MF1 : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0
                    (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrAU.d_inflate____str__10))
                                    (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                            (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w))))).
    { apply mfa0_F; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply mfa0_S; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply mfa0_Z; [exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    exact (mfa0_trans v _ _ _ _ MF1 MF2).
  Qed.

                                                                                      
  Lemma lmemAN_rset : forall w r' M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v w M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r w r') M.
  Proof using.
    intros [s c r] r' M (n0 & HM) Ep Eo Er El. exists n0.
    apply (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r' n0) M HM); destruct r, r'; cbn in *;
      first [assumption | reflexivity].
  Qed.

                                                                                                             
  Lemma lmemAN_tmp : forall w M o x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v w M -> 0 <= o ->
    (o + 8 <= 24 \/ (232 <= o /\ o + 8 <= 240) \/ (320 <= o /\ o + 8 <= 328) \/ (512 <= o /\ o + 8 <= 520)
     \/ (544 <= o /\ o + 8 <= 560)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + o)) (Z_to_le_bytes 8 x)).
  Proof using C. intros w M o x (n0 & HM) H0 H1 Hp. exists n0. exact (lmemA_tmp v C _ _ o x HM H0 H1 Hp). Qed.

                                                                        
  Lemma cent_sh6 : forall here, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here < 64 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8) mod 2 ^ 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here.
  Proof using.
    intros here Hcb. pose proof (icl_cent_bits here) as E.
    change (2 ^ 6) with 64. change (2 ^ 8) with 256 in E |- *.
    revert E. generalize (icl_cent here / 256). intros y E. clear - E Hcb. Z.div_mod_to_equations. lia.
  Qed.

                                                                                                               
                                     
  Lemma r16_tail : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.LMEMAn v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.clkeep w0 w ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXc v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl2a.icl_cent here / 2 ^ 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) - 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 152) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 16) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 232) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A.InflA_ClMa.ia_clinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) ->
    1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= 10 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) <> 0 ->
     exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B16) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl5a.icl_F) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ iclf w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_w here 2 w) R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) - 1)) (3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_b here 2 w))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = 0 ->
        exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B16) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ run_postA w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.badw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.dropw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) w)) R' M').
  Proof using C FP.
    intros w0 M0 w R M here HMn MF HX RG KP HF G23 G29 G26 G28 G14 G20 G17 G16 G5 G7 G12 G15 C8 C16 C232 Hm CI Hlt
           Hcb Hk.
    pose proof HMn as (HN & C512). pose proof HN as (n0 & HM0).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM0) as (Zs & _).
    pose proof (la_lens _ _ _ HM0) as ML. cbn [wset_r w_s w_c w_r] in ML.
    pose proof (ia_fs v _ M 456 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M 472 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C472.
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM0); lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    pose proof (icl_cent_range here) as Rc.
    assert (Hsh : 0 <= icl_cent here / 2 ^ 8 < 2 ^ 24)
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    pose proof (cent_sh6 here ltac:(lia)) as Hshm.
    assert (Hcb0 : 0 <= code_bits here) by lia.
    split.
    -                                                          
      intros H0.
      assert (Clv : 0 < is_have (w_s w) ->
                    cell s6a_segs M (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) 2
                         (arr_get (is_lens (w_s w)) (is_have (w_s w) - 1))).
      { intros _. pose proof (ML (is_have (w_s w) - 1) ltac:(lia)) as Cl.
        replace (S + 168 + 2 * (is_have (w_s w) - 1)) with (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) in Cl by lia.
        exact Cl. }
      pose proof (CL15 (is_have (w_s w) - 1) ltac:(lia)) as L15.
      pose proof (icl_r16_body M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) (icl_cent here / 2 ^ 8)
                    (is_have (w_s w)) (arr_get (is_lens (w_s w)) (is_have (w_s w) - 1))) as W. iaA_feedq W.
      destruct W as (R1 & MS & R1_23 & R1_13 & R1_30 & FR1).
      set (M1 := wbytes (wbytes M (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits (w_r w) - code_bits here)))
                        (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits (w_r w) - code_bits here - 2))).
      exists R1, M1. split; [exact MS|].
      assert (Ec : 3 + rep_b here 2 w = (ir_hold (w_r w) / 2 ^ code_bits here) mod 4 + 3).
      { unfold rep_b, dropw. cbn [wset_r w_r irset_bits irset_hold ir_hold].
        assert (Hsh0 : 0 <= Z.shiftr (ir_hold (w_r w)) (code_bits here))
          by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
        rewrite InflateInvDec.BITSv_mod by lia.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. lia. }
      pose proof (Z.mod_pos_bound (ir_hold (w_r w) / 2 ^ code_bits here) 4 ltac:(lia)) as Bm.
      pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold) as SH1.
      pose proof (shiftr_lt (Z.shiftr (ir_hold (w_r w)) (code_bits here)) (ir_bits (w_r w) - code_bits here) 2
                    ltac:(lia) SH1) as SH2.
      assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= FA + 320 \/ FA + 328 <= a) ->
                     cell s6a_segs M a n y -> cell s6a_segs M1 a n y).
      { intros a n y Ha0 Ha1 Ha Cy. unfold M1.
        apply cell_write_other; [apply cell_write_other; [exact Cy | ..] | ..]; rewrite ?length_Z_to_le_bytes'; cbn; lia. }
      unfold iclf. cbv zeta. unfold rep_w, dropw.
      cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
      rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia.
      rewrite (wrap32_id (ir_bits (w_r w) - code_bits here - 2)) by lia.
      split; [split; [| apply Wo; [lia | cbn; lia | lia | exact C512]]|].
      { apply lmemAN_rset; [apply lmemAN_rset; [| reflexivity | reflexivity | reflexivity | reflexivity]
                           | reflexivity | reflexivity | reflexivity | reflexivity].
        unfold M1. apply lmemAN_tmp; [apply lmemAN_tmp; [exact HN | lia | lia | exact Rput] | lia | lia | exact Rput]. }
      split; [unfold M1; apply mfa0_F; [exact C | | lia | rewrite length_Z_to_le_bytes'; cbn; lia];
              apply mfa0_F; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]|].
      split; [exact HX|].
      split.
      { unfold RGA. cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next ir_left ir_put].
        refine (conj Rn (conj Rh (conj Rnh (conj _ (conj SH2 (conj Rlf (conj Rput Rin))))))). lia. }
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; assumption|].
      split; [rewrite R1_23, !Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [unfold M1; apply cell_write_same; [lia | cbn; lia]|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G28|].
      split; [iaA_keepr; exact G17|]. split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G5|].
      split; [iaA_keepr; exact G7|]. split; [iaA_keepr; exact G12|]. split; [iaA_keepr; exact G15|].
      split; [apply Wo; [lia | cbn; lia | lia | exact C8]|].
      split; [apply Wo; [lia | cbn; lia | lia | exact C16]|].
      split; [apply Wo; [lia | cbn; lia | lia | exact C232]|].
      split; [rewrite R1_13, Ec; reflexivity|]. split; [exact R1_30|].
      split; [exact Hm|]. split; [exact CI|]. split; [exact Hlt|]. split; [rewrite Ec; lia | lia].
    -                                          
      intros H0.
                                                                                                               
      assert (Clv : 0 < is_have (w_s w) -> cell s6a_segs M (S + 168 + (is_have (w_s w) - 1) * 2 ^ 1) 2 0)
        by (intros X; exfalso; lia).
      pose proof (icl_r16_bad M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) (icl_cent here / 2 ^ 8)
                    (is_have (w_s w)) 0) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_23 & FR1).
      set (M1 := wbytes M (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits (w_r w) - code_bits here))).
      assert (HMn1 : LMEMAn v (dropw (code_bits here) w) M1).
      { split.
        - unfold dropw. apply lmemAN_rset; [| reflexivity | reflexivity | reflexivity | reflexivity].
          unfold M1. apply lmemAN_tmp; [exact HN | lia | lia | exact Rput].
        - unfold M1. apply cell_write_other; [exact C512 | ..]; rewrite ?length_Z_to_le_bytes'; cbn; lia. }
      destruct (cl_bad_exit false w0 M0 (dropw (code_bits here) w) R1 M1 HMn1
                  ltac:(unfold M1; apply mfa0_F; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia])
                  HX
                  ltac:(unfold RGA, dropw; cbn [wset_r w_s w_r w_c irset_bits irset_hold ir_hold ir_bits ir_have ir_next
                                                 ir_left ir_put];
                        pose proof (shiftr_lt (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here) ltac:(lia) Rhold);
                        rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia;
                        refine (conj Rn (conj Rh (conj Rnh (conj _ (conj _ (conj Rlf (conj Rput Rin))))))); lia)
                  KP
                  ltac:(unfold LFIXc, LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(unfold dropw; cbn [wset_r w_r irset_bits irset_hold ir_hold];
                        rewrite R1_23, Z.shiftr_div_pow2 by lia; reflexivity)
                  ltac:(unfold M1, dropw; cbn [wset_r w_r irset_bits irset_hold ir_bits];
                        rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia;
                        apply cell_write_same; [lia | cbn; lia])
                  ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G28))
        as (R2 & M2 & MS2 & POST).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact POST].
  Qed.

                                                                                                              
                                                                                                
  Lemma iclc_r16 : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte)
                          (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.iclc v w0 M0 w R M here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 16 ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.cl_need here w with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun (Some (len, copy)) w2 =>
        exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl5a.icl_F) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ iclf w0 M0 w2 R' M' len copy
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun None w2 =>
        exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ run_postA w0 M0 w2 R' M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave wl =>
        exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.leave_postA v w0 M0 wl R' M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP.
    intros w0 M0 w R M here HC Hv.
    destruct HC as (HM & C512 & MF & HX & RG & KP & HF & G23 & G31 & G29 & G25 & G26 & G30 & G11 & G17 & G16 & G5
                    & G7 & G12 & G15 & C8 & C16 & C232 & Hm & CI & Hlt & (ix & Bix & Eix) & G13 & G14 & G20 & Rh & Hcb
                    & Hcbb).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF5 : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_in _ _ _ HM) as Min.
    pose proof (la_nextc _ _ _ HM) as C536.
    pose proof (ia_fs v _ M 432 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ M 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ M 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472.
    assert (WS : forall y : word, S + 156 <= bv_unsigned y < S + 808 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof RG as (Rn & Rh0 & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Rhold|]. apply Z.pow_le_mono_r; lia. }
    assert (Hx64 : 0 <= I0 + ir_next (w_r w) < 2 ^ 64) by lia.
    assert (G13' : getr R 13 = zw (icl_cent here)) by (unfold icl_cent; rewrite Z.mod_small by lia; exact G13).
    assert (G20' : getr R 20 = zw (icl_cent here / 2 ^ 8)) by (unfold icl_cent; rewrite Z.mod_small by lia; exact G20).
    assert (HMn : LMEMAn v w M) by exact (lmemAn_of v w M HM C512).
    destruct (Z_le_gt_dec (code_bits here + 2) (ir_bits (w_r w))) as [Hk|Hk].
    -                  
      assert (HN : NEEDBITS (code_bits here + 2) w = ARun tt w) by (apply needbits_k_done; lia).
      pose proof (icl_r16_go M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) here (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_19 & R1_13 & R1_28 & FR1).
      pose proof (icl_r16_ent M R1 FA (I0 + ir_next (w_r w)) (ir_bits (w_r w))) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_28 & R2_29 & FR2).
      destruct (r16_tail w0 M0 w R2 M here HMn MF HX RG KP) as (T1 & T2); try (iaA_keepr; assumption); try lia.
      { unfold LFIXc, LFIXcp. iaA_keepr. exact HF. }
      destruct (Z.eq_dec (is_have (w_s w)) 0) as [H0|H0].
      + rewrite (need16_bad here w w Hv HN H0). destruct (T2 H0) as (R3 & M3 & MS3 & P).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                              | exact P].
      + rewrite (need16 here w w Hv HN H0). destruct (T1 H0) as (R3 & M3 & MS3 & P).
        exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))
                              | exact P].
    -                                 
      pose proof (icl_r16_pull M R FA S (ir_hold (w_r w)) (ir_bits (w_r w)) here (is_have (w_s w))
                    (is_nlen (w_s w) + is_ndist (w_s w)) (ir_have (w_r w)) (I0 + ir_next (w_r w))) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_19 & R1_13 & R1_28 & FR1).
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      +                                                          
        assert (HN : NEEDBITS (code_bits here + (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7)) w
                     = ALeave w).
        { replace (if code_val here =? 16 then 2 else if code_val here =? 17 then 3 else 7) with 2
            by (rewrite Hv; reflexivity).
          exact (nb_leave 7 (code_bits here + 2) w ltac:(lia) H0). }
        rewrite (need_leave here w w ltac:(lia) HN).
        destruct (icl_p16_dry RNG M R1 ltac:(iaA_keepr; rewrite G26, H0; reflexivity)) as (R2 & MS2 & FR2).
        pose proof (la_retc _ _ _ HM) as C264.
        pose proof (cell_mod s6a_segs M (FA + 264) 8 _ (ir_ret (w_r w) mod 2 ^ 64) C264
                      ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264'.
        assert (Hrt : 0 <= ir_ret (w_r w) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fs v _ M 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
        assert (HFK : 0 <= ca_FK v < 2 ^ 64) by (pose proof (ia_FK v C); lia).
        first [ pose proof (ia_leave_rep M R2 FA S ZP (ir_ret (w_r w) mod 2 ^ 64) RNG) as W
              | pose proof (ia_leave_rep M R2 FA S ZP (ca_FK v) (ir_ret (w_r w) mod 2 ^ 64) RNG) as W ].
        iaA_feedq W.
        specialize (W (I0 + ir_next (w_r w)) (ir_have (w_r w)) (ir_bits (w_r w))). iaA_feedq W.
        destruct W as (R3 & MS3 & R3_5 & R3_17 & R3_26 & FR3).
        exists R3, (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + ir_have (w_r w)))).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        rewrite H0, Z.add_0_r.
        pose proof (lmemA_next v w (w_r w) M C HM eq_refl eq_refl eq_refl eq_refl Rput) as HM'.
        assert (MF' : MFRAMEA0 v (ir_put (w_r w)) (ir_put (w_r w)) M0
                        (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w)))))
          by (apply mfa0_F; [exact C | exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]).
        destruct w as [s c r]. cbn [w_r wset_r] in *.
        destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
        unfold leave_postA, loop_postA.
        split; [| rewrite <- K1; exact MF'].
        split; [exists (ir_ret r); destruct r; exact HM'|]. split; [exact HX|]. split; [exact K6|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
        split; [iaA_keepr; repeat split; assumption|].
        split; [split; [rewrite R3_17; cbn [w_r w_s w_c]; first [reflexivity | f_equal; lia
                                         | match goal with |- ?G => idtac "G17" G end; fail]|];
                split; [iaA_keepr; exact G23 | rewrite R3_5; cbn [w_r w_s w_c]; first [reflexivity | f_equal; lia
                                         | match goal with |- ?G => idtac "G5" G end; fail]]|].
        rewrite R3_26. apply zw_neg_mod.
      +                                                                    
        destruct (RGA_pull1 v C w RG ltac:(lia) ltac:(lia)) as (RG1 & Ph & Pb & Pv & Pn & Hby).
        pose proof (Min (ir_next (w_r w)) ltac:(lia)) as Cby. cbv beta in Cby.
        replace (I0 + 1 * ir_next (w_r w)) with (I0 + ir_next (w_r w)) in Cby by lia.
        assert (HN : NEEDBITS (code_bits here + 2) w = ARun tt (pull1 w))
          by (exact (nb_pull 7 (code_bits here + 2) w ltac:(lia) H1 ltac:(rewrite Pb; lia))).
        destruct (ia_in4 v RNG FP C _ _ HM ltac:(lia)) as (Zp4 & AmP4 & FpP4 & FpPs4).
        pose proof (icl_p16_done M R1 (ir_hold (w_r w)) (ir_bits (w_r w)) (code_bits here + 2) (ir_have (w_r w))
                      (I0 + ir_next (w_r w)) (arr_get (ic_input (w_c w)) (ir_next (w_r w))) I0 NI) as W.
        iaA_feedq W.
        destruct W as (R2 & MS2 & R2_23 & R2_31 & R2_29 & R2_11 & R2_13 & R2_28 & R2_26 & FR2).
        assert (HMn1 : LMEMAn v (pull1 w) M).
        { split; [| exact C512].
          apply lmemAN_rset; [exact (LMEMAN_of v _ _ HM) | reflexivity | reflexivity | reflexivity | reflexivity]. }
        destruct (r16_tail w0 M0 (pull1 w) R2 M here HMn1 MF
                    (LXA_rset v w (w_r (pull1 w)) HX eq_refl eq_refl eq_refl eq_refl) RG1
                    (clkeep_rset w0 w (w_r (pull1 w)) KP eq_refl eq_refl eq_refl eq_refl))
          as (T1 & T2); try (iaA_keepr; assumption); try lia.
        { unfold LFIXc, LFIXcp. iaA_keepr. exact HF. }
        { rewrite R2_23, Ph. f_equal. lia. }
        { rewrite R2_29, Pb. reflexivity. }
        { rewrite R2_26, Pv. reflexivity. }
        { rewrite R2_28, Pn. f_equal. lia. }
        destruct (Z.eq_dec (is_have (w_s w)) 0) as [H0|H0].
        * rewrite (need16_bad here w (pull1 w) Hv HN H0). destruct (T2 H0) as (R3 & M3 & MS3 & P).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P].
        * rewrite (need16 here w (pull1 w) Hv HN H0). destruct (T1 H0) as (R3 & M3 & MS3 & P).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P].
  Qed.
End R16.
End FXG.
