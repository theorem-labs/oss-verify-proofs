                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                            
                                                                                                                               
                                                                                
                                                                                                         
                                                                                                               
               
                                                                                                                      
                                                                                                                  
                                                                                                                
                                                                                                       
                                                                                                                 
                                                                                                        
                                                                                                              
                                                           
                                                                                                                       
                                                                                          
                                                                                                                                                                                                    
                                                                                                                  
                                                                                                                   
                                                                                                             
                                    
                                                                                                                   
                                                                                                                       
                                              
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
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR4a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma disp_LENLENS : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_LENLENS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

                                                                                                                  
                                                                                                 
Lemma ll_call_it : forall s t, t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll_call s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s) 0 19 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s) 0 7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s)
  = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work t).
Proof.
  intros s t Et.
  assert (E0 : ll_call s = inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s))
    by (unfold ll_call; reflexivity).
  rewrite <- E0, <- Et. exact (it_eta t).
Qed.

Lemma ll_ok_pinvc : forall NI NO WN TOT0 s c r t, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s = 19 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 0 ->
  t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll_call s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.ll_S1 s t) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r 0)).
Proof.
  intros NI NO WN TOT0 s c r t HI HO PI Hm H19 Hret Et.
                                                       
  exact (lenlens_codelens_pinvc NI NO WN TOT0 HI HO s c r _ _ _ _ _ PI Hm H19 (ll_call_it s t Et) Hret).
Qed.

Section Ends.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Variable HPv : (word -> option byte) -> Prop.
  Hypothesis HPmf : forall put0 put1 M M', HPv M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v ->
                    HPv M'.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | zg | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg
                                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg]);
    first [assumption | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; [lia | zg]].
                                                                                                                    
                                                                                                                   
                                                                                                         
  Local Ltac open_lcr HL Mx :=
    destruct HL as (HMn & HP & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L21 & L27 & L24 & L3 & L4 & L23 & L22 & L20
                    & L26 & L19 & L10 & C512 & Hm & H19 & PI & Hret);
    let HMo := fresh "HMo" in
    pose proof HMn as HMo; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR1a.llmem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN in HMo; destruct HMo as (n0 & HM); cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r] in HM;
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin);
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI);
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia;
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia;
    assert (AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; lia);
    assert (FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544) by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub RNG FA 672); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpF v RNG FP C) | lia | lia]);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpS v RNG FP) as FpS;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpSs v RNG FP C) as FpSs; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZ v RNG FP) as FpZ; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZs v RNG FP C) as FpZs;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_sh _ _ _ HM) as (Zs & Zz & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_FK v C) as HFK0;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 408 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C408;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 480 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C480;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 432 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C432;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 504 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C504;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 488 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C488; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD in C488;
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (WS156 : forall y : word, S + 156 <= bv_unsigned y < S + 160 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (W264 : forall y : word, FA + 264 <= bv_unsigned y < FA + 272 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM); lia);
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM); lia);
    assert (HFK : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v < 2 ^ 64) by lia.
                                                                                                     
  Local Ltac lcr_bounds r :=
    assert (Hx64 : 0 <= I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r < 2 ^ 64) by lia;
    assert (Hhave : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 64) by lia;
    assert (Hbits : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < 2 ^ 64) by lia.

                                                   
  Lemma ll_bad : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                        (t : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr * Z * Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR4a.lcr v HPv w0 M0 s2 c r t R M -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = -1) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll4a.icd_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.ll_S1 s2 t) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_code_lengths_set)
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)))) R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s2 c r t R M HL Hret1. open_lcr HL M. lcr_bounds r.
    assert (Hputn : 0 <= ir_put (irset_next r n0) <= NO) by exact Rput.
    pose proof (ia_fs v _ _ 224 _ HM ltac:(unfold ia_fslots; ia_inl)) as C224.
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None)
      by (intros y Hy; apply (la_map_Z _ _ _ HM); lia).
    assert (R10 : getr R 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t mod 2 ^ 64)) by (rewrite zw_mod; exact L10).
    assert (Hrt : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t mod 2 ^ 64 <> 0).
    { destruct Hret1 as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
                                                                
    pose proof (icd_bad M R FA S ZP (ca_FK v) (ir_bits r) (ir_have r) (I0 + ir_next r)) as W. iaA_feedq W.
    specialize (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t mod 2 ^ 64)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_1 & R1_5 & R1_17 & R1_15 & FR1).
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M3 := Mx) in * end.
    replace itab_D with pca_disp in MS1 by reflexivity.
                                                                                                                     
    pose proof (lmemA_ret v C (mkW (ll_S1 s2 t) c (irset_next r n0)) (irset_ret (irset_next r n0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)) M
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t mod 2 ^ 64) HM eq_refl eq_refl eq_refl eq_refl Hputn
                  ltac:(rewrite Z.mod_mod by lia; reflexivity)) as HM0.
    cbn [wset_r] in HM0.
    pose proof (lmemA_msg v (mkW (ll_S1 s2 t) c (irset_ret (irset_next r n0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t))) _
                  MSG_invalid_code_lengths_set AddrAU.d_inflate____str__9 C HM0 Rput
                  ltac:(right; vm_compute; left; reflexivity)) as HM1.
    cbn [wset_c w_s w_c w_r] in HM1.
    pose proof (lmemA_upd_mode v (mkW (ll_S1 s2 t) (icset_msg c MSG_invalid_code_lengths_set)
                                      (irset_ret (irset_next r n0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t))) _ BAD C HM1 Rput) as HM2.
    cbn [wset_s w_s w_c w_r] in HM2.
    pose proof (lmemA_next v (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                                  (irset_ret (irset_next r n0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)))
                  (irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)) _ C HM2 eq_refl eq_refl eq_refl eq_refl Rput) as HM3.
    cbn [wset_r] in HM3.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & _ & Xmsg & _).
    assert (HX3 : LXA v (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                             (irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t)))).
    { apply (LXA_chg v s2 c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold LENLENS, HEAD. lia.
      - rewrite Hm. unfold LENLENS, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - cbn [ir_ret irset_ret]. lia.
      - cbn [ic_msg icset_msg]. unfold MSG_invalid_code_lengths_set. lia. }
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M M3).
    { unfold M3.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF3 ltac:(lia) ltac:(lia)) as HP3.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0 M3).
    { rewrite <- K1. exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF3)). }
    assert (SB3 : same_blocksA (w_s w0) (iset_mode (ll_S1 s2 t) BAD)).
    { apply (sbA_trans _ s2); [exact K6 | split; [reflexivity | split; reflexivity]]. }
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA. iaA_keepr. repeat split; assumption. }
    assert (B23 : getr R1 23 = zw (ir_hold r)) by (iaA_keepr; exact L23).
    assert (HM3' : LMEMA v (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                                (irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t))) M3) by exact HM3.
    destruct (bad_head v C RNG FP HPv HPmf w0 M0 (mkW (iset_mode (ll_S1 s2 t) BAD) (icset_msg c MSG_invalid_code_lengths_set)
                (irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t))) R1 _ HM3' HX3 HF1 R1_17 B23 R1_5 eq_refl Rput
                ltac:(cbn [w_r ir_next irset_ret]; lia) HP3 MFA SB3) as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact POST | exact HP2].
  Qed.

                                                                                                   
  Lemma ll_ok : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                       (t : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr * Z * Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR4a.lcr v HPv w0 M0 s2 c r t R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret t = 0 -> t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_LenlensS.ll_call s2 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll4a.icd_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll4a.icl_A) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.ENTRYA_W v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.ll_S1 s2 t) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r 0)) R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.ll_S1 s2 t) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r 0))
      /\ HPv M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.ll_S1 s2 t) 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS).
  Proof using C FP HPmf.
    intros w0 M0 s2 c r t R M HL Hret0 Et. open_lcr HL M. lcr_bounds r.
    assert (Hputn : 0 <= ir_put (irset_next r n0) <= NO) by exact Rput.
    assert (R10 : getr R 10 = zw 0) by (rewrite L10, Hret0; reflexivity).
                                                                             
    pose proof (icd_ok M R FA S (ca_FK v) (ir_bits r) (ir_have r) (I0 + ir_next r)) as W. iaA_feedq W.
    destruct W as (R1 & MS1 & R1_1 & R1_5 & R1_17 & R1_10 & R1_11 & FR1).
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
                                                                                                             
    pose proof (lmemA_upd_have v (mkW (ll_S1 s2 t) c (irset_next r n0)) M 0 C HM Hputn) as HMa.
    cbn [wset_s w_s w_c w_r] in HMa.
    pose proof (lmemA_ret v C (mkW (iset_have (ll_S1 s2 t) 0) c (irset_next r n0)) (irset_ret (irset_next r n0) 0) _ 0
                  HMa eq_refl eq_refl eq_refl eq_refl Hputn eq_refl) as HMb.
    cbn [wset_r] in HMb.
    pose proof (lmemA_upd_mode v (mkW (iset_have (ll_S1 s2 t) 0) c (irset_ret (irset_next r n0) 0)) _ CODELENS C HMb
                  Hputn) as HMc.
    cbn [wset_s w_s w_c w_r] in HMc.
    pose proof (lmemA_next v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret (irset_next r n0) 0))
                  (irset_ret r 0) _ C HMc eq_refl eq_refl eq_refl eq_refl Hputn) as HMd.
    cbn [wset_r] in HMd.
    assert (HM1 : LMEMA v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0)) M1)
      by exact HMd.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & _ & Xmsg & _).
    assert (HX1 : LXA v (mkW (iset_mode (iset_have (ll_S1 s2 t) 0) CODELENS) c (irset_ret r 0))).
    { apply (LXA_chg v s2 c r _ _ _ HX); try reflexivity.
      - rewrite Hm. unfold LENLENS, HEAD. lia.
      - rewrite Hm. unfold LENLENS, BAD. lia.
      - cbn [is_mode iset_mode]. unfold live_modeA, CODELENS, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, CODELENS, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold CODELENS, FLAGS. lia.
      - cbn [ir_ret irset_ret]. lia.
      - exact Xmsg. }
    pose proof (ll_ok_pinvc NI NO WN TOT0 s2 c r t ltac:(pose proof (ia_I0 v C); lia)
                  ltac:(pose proof (ia_P0 v C); lia) PI Hm H19 Hret0 Et) as PIC.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    exists R1, M1. split; [exact MS1|].
    split.
    - split; [exact HM1|]. split; [exact HX1|].
      split; [unfold LFIXA_W; iaA_keepr; repeat split; assumption|].
      split; [unfold LVARSA; cbv zeta; cbn [w_r irset_ret ir_next ir_have ir_hold ir_bits ir_left];
              split; [exact R1_17|]; split; [iaA_keepr; exact L23 | exact R1_5]|].
      unfold M1. wo.
    - split; [exact PIC|]. split; [exact (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia))|].
      split; [rewrite <- K1; exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF1))|].
      apply (sbA_trans _ s2); [exact K6 | split; [reflexivity | split; reflexivity]].
  Qed.
End Ends.
End FXG.
