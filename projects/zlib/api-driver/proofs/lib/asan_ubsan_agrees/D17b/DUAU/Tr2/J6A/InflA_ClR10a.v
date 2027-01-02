                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                            
                                                                                                                                
                                                                                
                                                                                                                  
                                                                                                                      
                                                                                                  
                                                                                                                   
                                                                                             
                                                                                             
                                                                                                              
                                                           
                                                                                                                                                                                                     
                                                                                                              
                                                       
                                                                                                                   
                                                                                                      
                                                                                                                    
                              
                                                                                                                
                                                                                                 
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflDisp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Lb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import InflA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR9a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Tail.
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
                                                           
  Local Ltac open_lr HL :=
    destruct HL as (HM & HP & MF & HX & RG & KP & L2 & L8 & L9 & L18 & L21 & L27 & L24 & L3 & L4 & L19 & L26 & L23
                    & C320 & C512 & C8 & C16 & Hm & Hge & HD & Hret0);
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
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_P0 v C) as (CP1 & CP2 & CP3).
                                                                          
  Local Ltac tail_slots HM Mx :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 504 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C504;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 480 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C480;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 488 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C488b;
    assert (C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mx (FA + 488) 8 16209) by exact C488b;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 408 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C408;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 224 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C224;
    assert (HFK : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v < 2 ^ 64) by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_FK v C); lia);
    assert (W264 : forall y : word, FA + 264 <= bv_unsigned y < FA + 272 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM); lia);
    assert (WS8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_Z _ _ _ HM); lia).

                                                                                                                        
  Lemma bad_tail : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s sk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                          (R : bvmap 5 word) (M : word -> option byte) (pc msg str ret : Z) (R1 : bvmap 5 word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR9a.lrA v HPv w0 M0 s sk c r R M -> (ret = 1 \/ ret = -1) -> -1 <= msg <= 27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_ok msg str ->                                             
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap sk = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits sk = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags sk = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict sk = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA s sk ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 264)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 str))
                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16209)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) ->
    (forall q, In q [2; 3; 4; 8; 9; 18; 21; 23; 24; 27]%bv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode sk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c msg) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r ret))) R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s sk c r R M pc msg str ret R1 HL Hret Hmsg Hok Ew Eb Ef Eh SB MS1 R1_1 R1_5 R1_17 R1_15 FR.
    open_lr HL.
    pose proof (lmemA_ret v C (mkW sk c r) (irset_ret r ret) M (ret mod 2 ^ 64) HM eq_refl eq_refl eq_refl eq_refl Rput
                  ltac:(rewrite Z.mod_mod by lia; reflexivity)) as HM1.
    cbn [wset_r] in HM1.
    pose proof (lmemA_msg v (mkW sk c (irset_ret r ret)) _ msg str C HM1 Rput Hok) as HM2.
    cbn [wset_c w_s w_c w_r] in HM2.
    pose proof (lmemA_upd_mode v (mkW sk (icset_msg c msg) (irset_ret r ret)) _ BAD C HM2 Rput) as HM3.
    cbn [wset_s w_s w_c w_r] in HM3.
    pose proof HX as X. unfold LXA in X. cbn [w_s w_c w_r] in X. destruct X as (_ & _ & _ & _ & _ & Xret & _).
    assert (HX3 : LXA v (mkW (iset_mode sk BAD) (icset_msg c msg) (irset_ret r ret))).
    { apply (LXA_chg v s c r _ _ _ HX).
      - rewrite Hm. unfold CODELENS, HEAD. lia.
      - rewrite Hm. unfold CODELENS, BAD. lia.
      - exact Ew.
      - exact Eb.
      - exact Ef.
      - exact Eh.
      - cbn [is_mode iset_mode]. unfold live_modeA, BAD, SYNC. lia.
      - cbn [is_mode iset_mode]. unfold bk_okA, BAD, LENEXT, DIST. split; intros X; discriminate X.
      - cbn [is_mode iset_mode]. unfold BAD, FLAGS. lia.
      - reflexivity.
      - cbn [ir_ret irset_ret]. lia.
      - cbn [ic_msg icset_msg]. exact Hmsg. }
    assert (MF3 : MFRAMEA0 v (ir_put r) (ir_put r) M
                    (wbytes (wbytes (wbytes M (zw (FA + 264)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 str)) (zw (S + 8)) (Z_to_le_bytes 4 16209))).
    { apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_Z v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF3 ltac:(lia) ltac:(lia)) as HP3.
    destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
    assert (MFA : MFRAMEA v (ir_put (w_r w0)) (ir_put r) M0
                    (wbytes (wbytes (wbytes M (zw (FA + 264)) (Z_to_le_bytes 8 (ret mod 2 ^ 64)))
                                    (zw (ZP + 48)) (Z_to_le_bytes 8 str)) (zw (S + 8)) (Z_to_le_bytes 4 16209))).
    { rewrite <- K1. exact (mfA_trans v _ _ _ _ _ _ MF (MFRAMEA_of0 v _ _ _ _ MF3)). }
    assert (SB3 : same_blocksA (w_s w0) (iset_mode sk BAD)).
    { apply (sbA_trans _ s); [exact K6|]. apply (sbA_trans _ sk); [exact SB | split; [reflexivity | split; reflexivity]]. }
    assert (KR : forall q, In q [2; 3; 4; 8; 9; 18; 21; 23; 24; 27]%bv -> getr R1 q = getr R q) by exact FR.
    assert (HF1 : LFIXA v R1).
    { unfold LFIXA.
      rewrite !(KR 2%bv), !(KR 8%bv), !(KR 9%bv), !(KR 18%bv), !(KR 21%bv), !(KR 27%bv), !(KR 24%bv), !(KR 3%bv),
        !(KR 4%bv) by ia_inl.
      repeat split; assumption. }
    assert (B23 : getr R1 23 = zw (ir_hold r)) by (rewrite (KR 23%bv) by ia_inl; exact L23).
    destruct (bad_head v C RNG FP HPv HPmf w0 M0 (mkW (iset_mode sk BAD) (icset_msg c msg) (irset_ret r ret)) R1 _ HM3
                HX3 HF1 R1_17 B23 R1_5 eq_refl Rput ltac:(cbn [w_r ir_next irset_ret]; lia) HP3 MFA SB3)
      as (R2 & M2 & MS2 & POST & HP2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact POST | exact HP2].
  Qed.

                                                  
  Lemma cle_lensbad : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                             (R : bvmap 5 word) (M : word -> option byte) (r1 : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr * Z * Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR9a.lrA v HPv w0 M0 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1) c r R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 = -1) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl6a.icl_LR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_literal_lengths_set)
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1)))) R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s c r R M r1 HL H10 Hret.
    pose proof HL as HL0. open_lr HL. tail_slots HM M.
    assert (R10 : getr R 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 mod 2 ^ 64)) by (rewrite zw_mod; exact H10).
    assert (Hrt : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 mod 2 ^ 64 <> 0).
    { destruct Hret as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
    assert (Hhv : 0 <= ir_have r < 2 ^ 64) by lia.
    assert (Hbits : 0 <= ir_bits r < 2 ^ 64) by lia.
    pose proof (icl_lens_bad M R FA S ZP (ca_FK v) (ir_have r) (ir_bits r)) as W. iaA_feedq W.
    specialize (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r1 mod 2 ^ 64)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_1 & R1_5 & R1_17 & R1_15 & FR1).
    apply (bad_tail w0 M0 s _ c r R M icl_LR _ AddrAU.d_inflate____str__12 _ R1 HL0 Hret); try reflexivity.
    - unfold MSG_invalid_literal_lengths_set. lia.
    - right; vm_compute; left; reflexivity.
    - split; [reflexivity | split; reflexivity].
    - exact MS1.
    - exact R1_1.
    - exact R1_5.
    - exact R1_17.
    - exact R1_15.
    - intros q Hq. cbn [In] in Hq.
      repeat (destruct Hq as [<-|Hq]; [apply FR1; reflexivity|]). destruct Hq.
  Qed.

                                                                             
  Lemma cle_dists : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                           (R : bvmap 5 word) (M : word -> option byte) (r1 : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr * Z * Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR9a.lrA v HPv w0 M0 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1) c r R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r1 <= 852 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl r1) = 1444 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work r1) = 288 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.ARRB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl r1) ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl6a.icl_LR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl7a.icl_DR) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR9a.lrA v HPv w0 M0 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_call2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1))) c r R' M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_call2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1)))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_call2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1)) = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_call2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1)) = 1
          \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_call2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_ClS.InflA_CodelensS.cd_S1 s r1)) = -1).
  Proof using C FP HPmf ITC.
    intros w0 M0 s c r R M r1 HL H10 Ht Lt Lw ABt.
    open_lr HL.
    set (s1 := cd_S1 s r1) in *.
    assert (En : is_next s1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r1) by reflexivity.
    pose proof HD as (QN & QD & QL & Alens & Awork & Acodes & AB).
    pose proof (ia_fs v _ _ 152 _ HM ltac:(unfold ia_fslots; ia_inl)) as C152.
    pose proof (ia_fs v _ _ 208 _ HM ltac:(unfold ia_fslots; ia_inl)) as C208.
    pose proof (ia_fs v _ _ 104 _ HM ltac:(unfold ia_fslots; ia_inl)) as C104.
    pose proof (ia_fs v _ _ 128 _ HM ltac:(unfold ia_fslots; ia_inl)) as C128.
    pose proof (ia_fs v _ _ 456 _ HM ltac:(unfold ia_fslots; ia_inl)) as C456.
    pose proof (ia_fs v _ _ 144 _ HM ltac:(unfold ia_fslots; ia_inl)) as C144.
    pose proof (ia_fs v _ _ 472 _ HM ltac:(unfold ia_fslots; ia_inl)) as C472.
    pose proof (ia_fs v _ _ 96 _ HM ltac:(unfold ia_fslots; ia_inl)) as C96.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    assert (Cnx : cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s1))
      by exact (isl_next s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Cnl : cell s6a_segs M (S + 148) 4 (is_nlen s))
      by exact (isl_nlen s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Cnd : cell s6a_segs M (S + 152) 4 (is_ndist s))
      by exact (isl_ndist s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (WS : forall y : word, S + 120 <= bv_unsigned y < S + 168 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    assert (HFK : 0 <= ca_FK v < 2 ^ 64) by (pose proof (ia_FK v C); lia).
    assert (Hhv : 0 <= ir_have r < 2 ^ 64) by lia.
    assert (Hbits : 0 <= ir_bits r < 2 ^ 64) by lia.
    assert (Hnxv : 0 <= S + 1384 + 4 * is_next s1 < 2 ^ 64) by lia.
    pose proof (icl_lens_ok M R FA S ZP (ca_FK v) (ir_have r) (ir_bits r)) as W. iaA_feedq W.
    specialize (W (is_nlen s) (is_ndist s) (S + 1384 + 4 * is_next s1)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & FR1).
    lazymatch type of MS1 with mstepsF _ _ _ (mkst _ _ ?Mx _) => set (M1 := Mx) in * end.
                                                                                    
    pose proof (lmemA_upd_distcode v (mkW s1 c r) M (CDyn (is_next s1)) C HM Rput) as HMa.
    cbn [wset_s w_s w_c w_r codeptr_addr] in HMa.
    pose proof (lmemA_upd_distbits v _ _ 6 C HMa Rput) as HMb. cbn [wset_s w_s w_c w_r] in HMb.
    set (sP := iset_distbits (iset_distcode s1 (CDyn (is_next s1))) 6) in *.
    assert (HMP : LMEMA v (mkW sP c r) M1) by exact HMb.
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1).
    { unfold M1.
      apply (mfa0_S v C); [| lia | rewrite length_Z_to_le_bytes'; zg].
      apply (mfa0_S v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; zg]. }
    pose proof (HPmf _ _ _ _ HP MF1 ltac:(lia) ltac:(lia)) as HP1.
    pose proof icl_DR_ok as RDR.
    assert (R1_11' : getr R1 11 = zw (S + 168 + 2 * is_nlen s)) by (rewrite R1_11; f_equal; lia).
    assert (Gpb : S + 140 = S + 136 /\ is_lenbits (w_s (mkW sP c r)) = 6
                  \/ S + 140 = S + 140 /\ is_distbits (w_s (mkW sP c r)) = 6) by (right; split; reflexivity).
    assert (EQn : forall t x b, is_next (iset_distbits (iset_distcode t x) b) = is_next t) by (intros; reflexivity).
    assert (Gnx : is_next (w_s (mkW sP c r)) = is_next s1) by exact (EQn s1 (CDyn (is_next s1)) 6).
    clear EQn.
    assert (GL15 : forall i, 0 <= i < is_ndist s -> arr_get (is_lens (w_s (mkW sP c r))) (is_nlen s + i) <= 15).
    { intros i Hi. pose proof (QL (is_nlen s + i) ltac:(lia)) as Q. exact (proj2 Q). }
    assert (GtyC : DISTS = CODES -> is_ndist s <= 19 /\ 6 = 7
                   /\ (forall i, 0 <= i < is_ndist s -> arr_get (is_lens (w_s (mkW sP c r))) (is_nlen s + i) <= 7))
      by (intros X; discriminate X).
    assert (GtyD : DISTS = DISTS -> is_ndist s <= 32) by (intros _; lia).
    assert (GtyL : DISTS = LENS -> is_ndist s <= 286) by (intros X; discriminate X).                      
    assert (Groom : is_next s1 + InftreesCoverage.it_room DISTS <= 1444)
      by (cbn [InftreesCoverage.it_room]; unfold ENOUGH_DISTS; lia).
    assert (Lt' : arr_len (is_codes (w_s (mkW sP c r))) = 1444) by exact Lt.
    assert (Lw' : arr_len (is_work (w_s (mkW sP c r))) = 288) by exact Lw.
    assert (AB' : ARRB (is_lens (w_s (mkW sP c r))) (is_work (w_s (mkW sP c r))) (is_codes (w_s (mkW sP c r))))
      by exact ABt.
    assert (Al' : arr_len (is_lens (w_s (mkW sP c r))) = 320) by exact Alens.
    assert (R1_2 : getr R1 2 = zw CSP) by (iaA_keepr; exact L2).
    assert (R1_4 : getr R1 4 = getr R0 4) by (iaA_keepr; exact L4).
                                                                                                                      
    remember (cd_call2 s1) as r2 eqn:Er2.
    assert (Er2' : r2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table DISTS (is_lens (w_s (mkW sP c r))) (is_nlen s) (is_ndist s)
                     (is_codes (w_s (mkW sP c r))) (is_next s1) 6 (is_work (w_s (mkW sP c r))))
      by (rewrite Er2; unfold cd_call2; reflexivity).
    destruct (itc_at v RNG HPv ITC (mkW sP c r) M1 R1 DISTS (is_nlen s) (is_ndist s) (is_next s1) 6 (S + 140)
                (zw icl_DR) r2 Er2' HMP HP1 Rput Al' Lt' Lw' AB' R1_2 R1_4 R1_10 R1_11' R1_12 R1_13
                R1_14 R1_15 R1_1 RDR Gpb Gnx ltac:(lia) ltac:(lia) ltac:(lia) GL15 GtyC GtyD GtyL ltac:(lia) ltac:(lia) Groom)
      as (R2 & M2 & MS2 & R2_10 & Hret & R2k & HM2 & HP2 & Hok & Lt2 & Lw2 & ABt2 & HG2 & HK2 & HE2 & HKA2).
    assert (HM2' : LMEMA v (mkW (cd_S2 s1 r2) c r) M2).
    { rewrite <- it_state_S2. replace (S + 140 =? S + 136) with false in HM2 by (symmetry; apply Z.eqb_neq; lia).
      exact HM2. }
    assert (C320a : cell s6a_segs M1 (FA + 320) 8 (ir_bits r)) by (unfold M1; wo).
    assert (C512a : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; wo).
    assert (C8a : cell s6a_segs M1 (FA + 8) 8 ((S + 152) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    assert (C16a : cell s6a_segs M1 (FA + 16) 8 ((S + 148) / 2 ^ 3 + 2147450880)) by (unfold M1; wo).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split.
    - split; [exact HM2'|]. split; [exact HP2|].
      split; [exact (mfA_trans v _ _ _ _ _ _ MF (mfA_trans v _ _ _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)
                       (mfA_itc v (ir_put r) M1 M2 (S + 140) HG2 (conj HE2 HKA2) ltac:(lia) ltac:(lia))))|].
      split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [iaA_keepr; exact L2|]. split; [iaA_keepr; exact L8|]. split; [iaA_keepr; exact L9|].
      split; [iaA_keepr; exact L18|]. split; [iaA_keepr; exact L21|]. split; [iaA_keepr; exact L27|].
      split; [iaA_keepr; exact L24|]. split; [iaA_keepr; exact L3|]. split; [iaA_keepr; exact L4|].
      split; [iaA_keepr; exact L19|]. split; [iaA_keepr; exact L26|]. split; [iaA_keepr; exact L23|].
      split; [exact (cell_frame v C M1 M2 (FA + 320) 8 _ HK2 ltac:(lia) ltac:(zg) C320a)|].
      split; [exact (cell_frame v C M1 M2 (FA + 512) 8 _ HK2 ltac:(lia) ltac:(zg) C512a)|].
      split; [exact (cell_frame v C M1 M2 (FA + 8) 8 _ HK2 ltac:(lia) ltac:(zg) C8a)|].
      split; [exact (cell_frame v C M1 M2 (FA + 16) 8 _ HK2 ltac:(lia) ltac:(zg) C16a)|].
      split; [exact Hm|]. split; [exact Hge|]. split; [exact HD | exact Hret0].
    - split; [exact R2_10 | exact Hret].
  Qed.

                                                   
  Lemma cle_distsbad : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (s s2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                              (R : bvmap 5 word) (M : word -> option byte) (ret : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR9a.lrA v HPv w0 M0 s s2 c r R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ret -> (ret = 1 \/ ret = -1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA s s2 ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl7a.icl_DR) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_distances_set) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r ret)))
                   R' M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
      /\ HPv M'.
  Proof using C FP HPmf.
    intros w0 M0 s s2 c r R M ret HL H10 Hret Ew Eb Ef Eh SB.
    pose proof HL as HL0. open_lr HL. tail_slots HM M.
    assert (R10 : getr R 10 = zw (ret mod 2 ^ 64)) by (rewrite zw_mod; exact H10).
    assert (Hrt : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    assert (Hrt0 : ret mod 2 ^ 64 <> 0).
    { destruct Hret as [E|E]; rewrite E;
        [change (1 mod 2 ^ 64) with 1 | change ((-1) mod 2 ^ 64) with 18446744073709551615]; lia. }
    assert (Hhv : 0 <= ir_have r < 2 ^ 64) by lia.
    assert (Hbits : 0 <= ir_bits r < 2 ^ 64) by lia.
    pose proof (icl_dists_bad M R FA S ZP (ca_FK v) (ir_have r) (ir_bits r)) as W. iaA_feedq W.
    specialize (W (ret mod 2 ^ 64)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_1 & R1_5 & R1_17 & R1_15 & FR1).
    apply (bad_tail w0 M0 s s2 c r R M icl_DR _ AddrAU.d_inflate____str__13 ret R1 HL0 Hret); try assumption.
    - unfold MSG_invalid_distances_set. lia.
    - right; vm_compute; left; reflexivity.
    - intros q Hq. cbn [In] in Hq.
      repeat (destruct Hq as [<-|Hq]; [apply FR1; reflexivity|]). destruct Hq.
  Qed.
End Tail.
End FXG.
