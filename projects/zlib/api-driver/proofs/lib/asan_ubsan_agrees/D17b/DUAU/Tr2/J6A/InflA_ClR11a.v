                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                            
                                                                                                                                
                                                                                
                                                                                       
                                                                                                                       
                                                                                                                       
                                                                                                                     
                                                                                                                      
                                                                                                            
                                                                                                               
                                                                                                                      
                                                                                             
                                                                                                              
                                                           
                                                                                                                                                                                                                                                                                                               
                                                                                                                 
                                                                                                                              
                                                                                                                                                                                                     
                                                                                                        
                                                                                                                  
                                                                                                                     
                                                                                                               
                                                                                                            
                                                                                                                     
                                                                                                                  
                                                                                                                      
                                                                                           
                                                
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Lb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import InflA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR10b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma icl_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_A = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS.
Proof. vm_compute. reflexivity. Qed.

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

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | zg | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg
                                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg]);
    first [assumption | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; [lia | zg]].

                                                                                                             
  Lemma RGA_of_pinvc : forall w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 w -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v w.
  Proof using.
    intros w P. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
    destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & Rb
                    & Rho & Rin & _).
    unfold RGA. cbv zeta.
    refine (conj Rn (conj Rh (conj Rnh (conj Rb (conj Rho (conj _ (conj _ Rin))))))); lia.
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

                                                                                             
  Lemma cl_go : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.ENTRYA_W v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS ->
    exists R' M',
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.iclr v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R' M')
      \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_E) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR3a.iclE v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R' M').
  Proof using C FP.
    intros s c r R M HE PI Hm.
    destruct HE as (HM & HX & HF & HV & C512).
    pose proof (RGA_of_pinvc _ PI) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_clinv_of_pinvc _ _ _ _ _ PI Hm) as CI. cbn [w_s] in CI.
    pose proof CI as (CnL & CnD & CH & Cok & Crep & Clb & CL15 & AL & AW & AC & AR).
    destruct (ctab_lenbits s Cok) as (ELC & Hlb & _).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
                                                                                                    
    pose proof (ia_fs v _ _ 432 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (ia_fs v _ _ 152 _ HM ltac:(unfold ia_fslots; ia_inl)) as C152.
    pose proof (ia_fs v _ _ 144 _ HM ltac:(unfold ia_fslots; ia_inl)) as C144.
    pose proof (ia_fs v _ _ 200 _ HM ltac:(unfold ia_fslots; ia_inl)) as C200.
    pose proof (ia_fs v _ _ 192 _ HM ltac:(unfold ia_fslots; ia_inl)) as C192.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (Cnl : cell s6a_segs M (S + 148) 4 (is_nlen s))
      by exact (isl_nlen s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Cnd : cell s6a_segs M (S + 152) 4 (is_ndist s))
      by exact (isl_ndist s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Chv : cell s6a_segs M (S + 156) 4 (is_have s))
      by exact (isl_have s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Clb' : cell s6a_segs M (S + 136) 4 (is_lenbits s))
      by exact (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Clc : cell s6a_segs M (S + 120) 8 (S + 1384)).
    { pose proof (isl_lencode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)) as X.
      cbn [iset_head is_lencode w_s wset_r] in X. rewrite ELC in X. cbn [codeptr_addr] in X.
      replace (S + 1384 + 4 * 0) with (S + 1384) in X by lia. exact X. }
                                                        
    assert (W0 : forall y : word, (FA + 8 <= bv_unsigned y < FA + 24) \/ (FA + 232 <= bv_unsigned y < FA + 240)
                                  \/ (FA + 320 <= bv_unsigned y < FA + 328) -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    assert (Hx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    assert (Hhve : 0 <= ir_have r < 2 ^ 64) by lia.
    assert (Hbits : 0 <= ir_bits r < 2 ^ 64) by lia.
    assert (Hhv : 0 <= is_have s <= 320) by lia.
                                                                                                                 
    set (M1 := wbytes (wbytes (wbytes (wbytes M (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r)))
                                      (zw (FA + 8)) (Z_to_le_bytes 8 ((S + 152) / 2 ^ 3 + 2147450880)))
                              (zw (FA + 16)) (Z_to_le_bytes 8 ((S + 148) / 2 ^ 3 + 2147450880)))
                      (zw (FA + 232)) (Z_to_le_bytes 8 (is_nlen s))).
    assert (HM1 : LMEMA v (mkW s c r) M1).
    { unfold M1.
      apply (lmemA_tmp v C); [| lia | lia | exact Rput].
      apply (lmemA_tmp v C); [| lia | lia | exact Rput].
      apply (lmemA_tmp v C); [| lia | lia | exact Rput].
      apply (lmemA_tmp v C); [exact HM | lia | lia | exact Rput]. }
    assert (C512' : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    assert (C320' : cell s6a_segs M1 (FA + 320) 8 (ir_bits r)) by (unfold M1; wo).
    assert (C8' : cell s6a_segs M1 (FA + 8) 8 ((S + 152) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (C16' : cell s6a_segs M1 (FA + 16) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (C232' : cell s6a_segs M1 (FA + 232) 8 (is_nlen s)) by (unfold M1; wo).
    assert (KP : clkeep (mkW s c r) (mkW s c r)) by (unfold clkeep; repeat split; reflexivity).
    destruct (Z_lt_le_dec (is_have s) (is_nlen s + is_ndist s)) as [Hlt|Hge].
    -                                                                 
      pose proof (icl_go_loop M R FA S (I0 + ir_next r) (is_have s) (is_nlen s) (is_ndist s) (is_lenbits s) (ir_have r)
                    (ir_bits r)) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_17 & R1_16 & R1_5 & R1_7 & R1_12 & R1_28 & R1_19 & R1_26 & R1_15 & FR1).
      unfold icl_go_mem in MS1. fold M1 in MS1.
      exists R1, M1. left. split; [exact Hlt|]. split; [rewrite <- icl_A_eq; exact MS1|].
      unfold iclr. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact C512'|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|].
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V23|]. split; [exact C320'|].
      split; [exact R1_19|]. split; [exact R1_26|]. split; [exact R1_28|].
      split; [exact R1_17|]. split; [exact R1_16|]. split; [exact R1_5|]. split; [exact R1_7|].
      split; [exact R1_12|]. split; [exact R1_15|].
      split; [exact C8'|]. split; [exact C16'|]. split; [exact C232'|].
      split; [exact Hm | exact CI].
    -                                                       
      pose proof (icl_go_exit M R FA S (I0 + ir_next r) (is_have s) (is_nlen s) (is_ndist s) (ir_have r)
                    (ir_bits r)) as W. iaA_feedq W.
      destruct W as (R1 & MS1 & R1_17 & R1_16 & R1_26 & R1_15 & FR1).
      unfold icl_go_mem in MS1. fold M1 in MS1.
      exists R1, M1. right. split; [exact Hge|]. split; [rewrite <- icl_A_eq; exact MS1|].
      unfold iclE. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact C512'|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|].
      split; [exact KP|].
      split; [unfold LFIXc, LFIXcp; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V23|]. split; [exact C320'|]. split; [exact R1_26|].
      split; [exact C8'|]. split; [exact C16'|]. split; [exact C232'|].
      split; [exact Hm|]. split; [exact CI | exact Hge].
  Qed.
End Go.

                        
Section Arm.
  Variable HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> HP v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> HP v RNG M'.
  Hypothesis ITC : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (HP v RNG) RNG.
  Hypothesis LENH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_L7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN_.                                                                    

  Theorem arm_CODELENS_W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.arm_stmtA_W OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODELENS HP.
  Proof using HP_mf ITC LENH.
    intros v RNG w R M C FP Hm HE PI HPM.
    destruct w as [s c r]. cbn [w_s] in Hm.
    pose proof (fun p0 p1 M0 M1 H MF H0 H1 => HP_mf v RNG p0 p1 M0 M1 C H MF H0 H1) as HPmf.
    pose proof (ITC v RNG C FP) as ITC'.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    destruct (InfcLoop.dispatch_okc ivar_16 (ca_flush v) (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia)
                (mkW s c r) PI)
      as (_ & AP).
    pose proof (res_put_of_apostc v _ _ AP) as PB.
    rewrite (disp_CODELENS (ca_flush v) (mkW s c r) Hm) in PB |- *.
    pose proof (RGA_of_pinvc v _ PI) as RG. pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _).
    cbn [w_r] in Rput.
    destruct (cl_go v C RNG FP s c r R M HE PI Hm) as (R1 & M1 & [(Hlt & MS1 & HR1) | (Hge & MS1 & HE1)]).
    - pose proof HR1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CI1').
      pose proof CI1' as (CnL & CnD & CH & _). cbn [w_s] in CnL, CnD, CH.
      pose proof (iclr_loop v C RNG FP 321 (mkW s c r) M (mkW s c r) R1 M1 HR1 Hlt
                    ltac:(cbn [w_s Z.of_nat Pos.of_succ_nat Pos.succ]; lia)) as L.
      destruct (codelens_while 321 (mkW s c r)) as [u w'|wl|rc wl] eqn:EW; [| | destruct L].
      + destruct u. destruct L as (R2 & M2 & [(MS2 & HE2) | (MS2 & RP & HB)]).
        * destruct w' as [s' c' r'].
          pose proof HE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm' & _).
          cbn [w_s] in Hm'.
          assert (NB : is_mode s' <> BAD) by (rewrite Hm'; unfold CODELENS, BAD; lia).
          pose proof (cw_pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) ltac:(lia) ltac:(lia) 321 _ _ PI Hm EW NB) as PI'.
          iv16; iv16_in PB; rewrite (arm_CODELENS_after (ca_flush v) (mkW s c r) s' c' r' EW NB) in PB |- *.
          destruct (icl_end v C RNG FP (HP v RNG) HPmf ITC' LENH (mkW s c r) M s' c' r' R2 M2 HE2 HPM PI' PB)
            as (R3 & M3 & pc3 & MS3 & POST & HP3).
          exists R3, M3, pc3.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact POST | exact HP3].
        * rewrite (arm_CODELENS_badA (ca_flush v) (mkW s c r) w' EW HB) in PB |- *.
          destruct RP as (HE3 & SB3 & MF3).
          exists R2, M2, (pca_arm BAD).
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [cbn [arm_postA]; split; [rewrite HB; reflexivity|]; split; [exact HE3|];
                  split; [exact SB3 | exact (MFRAMEA_of0 v _ _ _ _ MF3)]|].
          cbn [res_put_le] in PB. exact (HPmf _ _ _ _ HPM MF3 ltac:(cbn [w_r]; lia) PB).
      + rewrite (arm_CODELENS_leaveA (ca_flush v) (mkW s c r) wl EW) in PB |- *.
        destruct L as (R2 & M2 & MS2 & LP & MF3).
        exists R2, M2, pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [cbn [arm_postA]; split; [reflexivity|]; split; [exact LP | exact (MFRAMEA_of0 v _ _ _ _ MF3)]|].
        cbn [res_put_le] in PB. exact (HPmf _ _ _ _ HPM MF3 ltac:(cbn [w_r]; lia) PB).
    - iv16; iv16_in PB; rewrite (arm_CODELENS_after (ca_flush v) (mkW s c r) s c r (codelens_while_done 321 (mkW s c r) Hge)
                 ltac:(rewrite Hm; unfold CODELENS, BAD; lia)) in PB |- *.
      destruct (icl_end v C RNG FP (HP v RNG) HPmf ITC' LENH (mkW s c r) M s c r R1 M1 HE1 HPM PI PB)
        as (R3 & M3 & pc3 & MS3 & POST & HP3).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS3)|].
      split; [exact POST | exact HP3].
  Qed.
End Arm.
End FXG.
