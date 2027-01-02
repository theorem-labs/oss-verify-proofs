                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                            
                                                                                                                     
                                                                                                                 
                                                              
                                                                                                                  
                                                                                                                 
                                                                                         
                                                                                                                  
                                                                                                            
                                                                                                                 
                                                                             
                                                                                                                   
                                                                                                                
                                                                                                              
                                                           
                                                                                                                                         
                                                                                                                                                                                                   
                                                                                              
                                                                                                          
                                                                                                                 
                                                                                                                              
                                                                                                                                                                                                    
                                                                                                                   
                                                                                                                     
                                                                                                                     
                                                                                                                 
                                                                                                                   
                                                                                                                     
                                   
                                                                               
                                                                                 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMcF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Stored.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LitA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cp1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CpA1a.
              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module CP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Stored.InflA_Copy.

                            
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

                                                                                                              
                                                  
Lemma cpa_postA_chain : forall v w0 w1 M0 M1 res R' M' pc',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w1 M1 res R' M' pc' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1)) M0 M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 res R' M' pc'.
Proof.
  intros v w0 w1 M0 M1 res R' M' pc' HP SB MF. destruct res as [u w' | w' | rc w']; cbn in HP |- *.
  - destruct HP as (Hpc & HE & SB' & MF'). split; [exact Hpc|]. split; [exact HE|].
    split; [exact (same_blocksA_trans _ _ _ SB SB') | exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF')].
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
  - destruct HP as (Hpc & (HM & HX & SB' & HS) & MF'). split; [exact Hpc|].
    split; [split; [exact HM|]; split; [exact HX|]; split; [exact (same_blocksA_trans _ _ _ SB SB') | exact HS]|].
    exact (MFRAMEA_trans v _ _ _ _ _ _ MF MF').
Qed.

Section CpCall.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                  
  Lemma copy_callA : forall s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s <= 65535 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->                                    
    let k := Z.min (Z.min (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) in
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cp1a.icp_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (CP.copy_s s k) (CP.copy_c c r k) (CP.copy_r r k))) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun unit tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (CP.copy_s s k) (CP.copy_c c r k) (CP.copy_r r k))) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL Hh Hl RI CI HM HX HF HV C512 N4 k.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI0 & AmI).
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (Rf : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as Rs. pose proof (ia_fpSs v RNG FP C) as Rsh.
    let hide H := (let T := type of H in change (mhd T) in H) in hide DS6; hide DZS; hide DZF6.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    assert (F21' : getr R 21 = zw 2147450880) by (rewrite F21; reflexivity).
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
    pose proof CI as CI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI0.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (ia_am v C) as (Am_C & Am_F & _ & _ & _ & Am_I & Am_P & _). assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    assert (HNO : 0 < NO) by lia. assert (HNI : 0 < NI) by lia. specialize (Am_P HNO).
    pose proof (ia_o_P v C HNO) as OP.
    pose proof (ia_o_I v C HNI) as OI.
    pose proof (ia_d_IP v C) as DIP. unfold sep in DIP.
    assert (P47 : P0 + NO <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    unfold IA_CSTK in *.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hk : 0 < k /\ k <= is_length s /\ k <= ir_have r /\ k <= ir_left r) by (subst k; lia).
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> M y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
                                                                                                                      
    pose proof (icp_pre M R FA S (I0 + ir_next r) (ir_have r) (ir_left r) (is_length s) (P0 + ir_put r) (ir_bits r) RNG)
      as W.
    iaA_feedq W.
    destruct W as (R1 & Ms1 & P1 & P10 & P11 & P12 & P19 & P26 & P22 & P25 & P20 & Pfr).
    change (Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)) with k in P12, P19, P26.
                                                      
    pose proof (lmemA_tmp v C (mkW s c r) M 320 (ir_bits r) HM ltac:(lia) ltac:(lia) Hput) as K3.
    change (wbytes M (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))) with (icp_pre_mem M FA (ir_bits r)) in K3.
    set (M1 := icp_pre_mem M FA (ir_bits r)) in *.
                                               
    assert (Hn : Z.of_nat (Z.to_nat k) = k) by lia.
    pose proof (la_in _ _ _ K3) as Cin. cbn [w_c] in Cin.
    pose proof (InflMem.cells_rdn_bytes s6a_segs M1 I0 NI (arr_get (ic_input c)) (ir_next r) (Z.to_nat k) Cin ltac:(lia)
                  ltac:(lia) ltac:(lia) ltac:(lia)) as Hsrc.
    set (bs := cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat k)) in Hsrc.
    assert (Lbs : Z.of_nat (length bs) = k) by (subst bs; rewrite cbytes_length; exact Hn).
    pose proof (la_sh _ _ _ K3) as (_ & _ & ShI & ShP & _ & _ & _ & _ & _ & Stk).
    pose proof (la_awin _ _ _ K3) as (_ & AwI & AwP).
    pose proof (stkk_split M1 CSP 512 ltac:(clear - CC3; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Stk)
      as (_ & Stk4).
    assert (DPC : P0 + NO <= CSP - 16384 \/ CSP - 16384 + 16384 <= P0).
    { exact (ptw_iv P0 NO (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
               (fun x Hx Hc => proj1 (ia_d_sP v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))). }
    assert (DIC : I0 + NI <= CSP - 16384 \/ CSP - 16384 + 16384 <= I0).
    { exact (ptw_iv I0 NI (CSP - 16384) 16384 ltac:(lia) ltac:(lia)
               (fun x Hx Hc => proj1 (ia_d_sI v C x Hx) ltac:(clear - Hc; unfold IA_CSTK; lia))). }
    assert (RET : ret_ok (zw icp_R)) by (unfold icp_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
    destruct (AMEMCPY RNG M1 R1 (P0 + ir_put r) (I0 + ir_next r) (Z.to_nat k) bs (zw icp_R) CSP Hsrc)
      as (R2 & M2 & MS2 & R2_10 & R2_2 & FR2 & HA2 & Hstk2 & HG2 & Hinv2).
    - lia.
    - rewrite Hn. lia.
    - lia.
    - rewrite Hn. lia.
    - rewrite Hn. lia.
    - rewrite Hn. intros x Hx. apply (la_map_P _ _ _ K3). lia.
    - rewrite Hn. intros _.
      split; [exact (shz_sub M1 I0 NI (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                       ltac:(lia) (ShI ltac:(lia)))|].           
      split; [exact (shz_sub M1 P0 NO (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                       (ShP HNO))|].
      split; [exact (asan_win_sub M1 I0 NI (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia)
                       (AwI ltac:(lia)))|].
      exact (asan_win_sub M1 P0 NO (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia) (AwP HNO)).
    - exact (la_rt _ _ _ K3).
    - exact (la_inv _ _ _ K3).
    - unfold Callee6a.AM_STK, HIGHMEM_LO in *. lia.
    - lia.
    - exact Stk4.
    - intros x Hx. apply (la_map_cs _ _ _ K3). unfold Callee6a.AM_STK, IA_CSTK in *. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. lia.
    - rewrite Hn. unfold Callee6a.AM_STK. lia.
    - exact RET.
    - exact P1.
    - change (reg_get R1 2) with (getr R1 2). rewrite Pfr by reflexivity. exact F2.
    - exact P10.
    - exact P11.
    - change (reg_get R1 12) with (getr R1 12). rewrite P12, Hn. reflexivity.
    - exact (fa_img _ _ FP).
    - eapply rng_sub; [exact (fa_obj _ _ FP (CSP - IA_CSTK) IA_CSTK
                               ltac:(unfold ia_objs; cbn [In]; do 4 right; left; reflexivity)) | |];
        unfold Callee6a.AM_STK, IA_CSTK; lia.
    - rewrite Hn. eapply rng_sub; [exact (fa_in _ _ FP HNI) | lia | lia].
    - rewrite Hn. eapply rng_sub; [exact (fa_out _ _ FP HNO) | lia | lia].
    - rewrite Hn. intros _. split.
      + pose proof (fa_wsh_in _ _ FP (I0 + ir_next r) k ltac:(lia) ltac:(lia) ltac:(lia)) as X.
        unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in X. unfold win_sh. exact X.
      + pose proof (fa_wsh_out _ _ FP (P0 + ir_put r) k ltac:(lia) ltac:(lia) ltac:(lia)) as X.
        unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in X. unfold win_sh. exact X.
    -                                                                                      
      set (Mo := wbytes M1 (zw (P0 + ir_put r)) bs) in *.
      assert (HAo : agree_out [(P0 + ir_put r, k)] M1 Mo).
      { subst Mo. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite Lbs; lia |].
        intros y Hy. rewrite Lbs in Hy. cbn [in_franges]. lia. }
      assert (K4 : LMEMA v (mkW s c r) Mo).
      { apply (lmemA_rgen v (mkW s c r) (mkW s c r) M1 Mo [(P0 + ir_put r, k)] C K3 HAo);
          cbn [w_s w_c w_r].
        - intros x Hx. subst Mo. apply wbytes_grows. exact Hx.
        - subst Mo. apply mem_inv_wbytes; [exact (la_inv _ _ _ K3) | lia | rewrite Lbs; lia |].
          intros y Hy. rewrite Lbs in Hy. apply (la_map_P _ _ _ K3). lia.
        - intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (ia_rd_r_lit v C (x - P0) ltac:(lia) a n H x Hx ltac:(cbn [in_franges]; left; lia)).
        - eapply stk_shz0_agree; [exact HAo | | exact Stk].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (no_shadow_inS P0 NO (CSP - IA_CSTK) IA_CSTK y Am_P Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
        - reflexivity.
        - reflexivity.
        - intros M0 H. exact H.
        - pose proof (la_out _ _ _ K3) as X. cbn [w_r w_c] in X.
          eapply cells_agree_out; [exact HAo | | lia | lia | lia | exact X].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia.
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_putc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_nextc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_outc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_retc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - eapply cell_agree_out; [exact HAo | | lia | zg | exact (la_leftc _ _ _ K3)].
          intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)). }
      assert (K5 : LMEMA v (mkW s c r) M2).
      { apply (lmemA_stk v (mkW s c r) Mo M2 512 C K4 ltac:(lia) HA2); [| exact Hinv2 | exact Hstk2 | exact Hput].
        intros x Hx. apply HG2.
        destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r)) as [L1|L1];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r + k)) as [L2|L2]].
        - subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
        - apply (la_map_P _ _ _ K3). lia.
        - subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx. }
                                                            
      pose proof (la_sc _ _ _ K5) as Msc2. cbn [w_s] in Msc2.
      pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M2 S _ _ Msc2) as CL2. cbn [iset_head is_length] in CL2.
      pose proof (la_sh _ _ _ K5) as (ZS2 & _).
      pose proof (la_map_f _ _ _ K5) as MF2. pose proof (la_map_S _ _ _ K5) as MSm2.
      pose proof (ia_FK v C) as HFK.
      assert (AmC4 : amem_rng (CSP - Callee6a.AM_STK) Callee6a.AM_STK)
        by (unfold Callee6a.AM_STK; unfold amem_rng in *; lia).
      pose proof (ia_d_fC v C) as DfC. unfold IA_CSTK in DfC.
                                                                                  
      assert (FKP : forall o (w0 : nat) x, 0 <= o -> o + Z.of_nat w0 <= 512 -> cell s6a_segs Mo (FA + o) w0 x ->
                    cell s6a_segs M2 (FA + o) w0 x).
      { intros o w0 x Ho Hw Hc. eapply cell_agree_out; [exact HA2 | | lia | lia | exact Hc].
        intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin.
        destruct Hin as [Hin|[Hin|[]]].
        - unfold Callee6a.AM_STK in Hin. lia.
        - exact (no_shadow_inS FA (sp - FA) (CSP - Callee6a.AM_STK) Callee6a.AM_STK y Am_F' AmC4
                   ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia) Hin). }
      assert (FKO : forall o (w0 : nat) x, 0 <= o -> o + Z.of_nat w0 <= 512 -> cell s6a_segs M1 (FA + o) w0 x ->
                    cell s6a_segs Mo (FA + o) w0 x).
      { intros o w0 x Ho Hw Hc. eapply cell_agree_out; [exact HAo | | lia | lia | exact Hc].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)). }
      assert (C320 : cell s6a_segs M2 (FA + 320) 8 (ir_bits r)).
      { apply FKP; [lia | zg |]. apply FKO; [lia | zg |]. subst M1. unfold icp_pre_mem.
        apply cell_write_same; [lia | zg]. }
      pose proof (ia_fs v _ _ 408 _ K5 ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 480 _ K5 ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fs v _ _ 520 _ K5 ltac:(unfold ia_fslots; ia_inl)) as C520b.
      pose proof (la_putc _ _ _ K5) as C464b. cbn [w_r] in C464b.
      pose proof (la_nextc _ _ _ K5) as C536b. cbn [w_r] in C536b.
      pose proof (la_leftc _ _ _ K5) as C496b. cbn [w_r] in C496b.
      assert (W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M2 y <> None) by (intros y Hy; apply MF2; lia).
      assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M2 y <> None) by (intros y Hy; apply MF2; lia).
      assert (W464 : forall y : word, FA + 464 <= bv_unsigned y < FA + 472 -> M2 y <> None) by (intros y Hy; apply MF2; lia).
      assert (W92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M2 y <> None) by (intros y Hy; apply MSm2; lia).
      assert (HkP : 0 < k /\ k <= ir_have r /\ k <= ir_left r /\ k <= is_length s) by lia.
      assert (HnxP : 0 < I0 + ir_next r /\ I0 + ir_next r + k < 2 ^ 63) by lia.
      assert (HputP : 0 < P0 + ir_put r /\ P0 + ir_put r + k < 2 ^ 63) by lia.
                                                                                
      pose proof (icp_post M2 R2 FA S FK (I0 + ir_next r) (ir_have r) (ir_left r) (is_length s) (P0 + ir_put r) k
                    (ir_bits r) RNG) as W.
      iaA_feedq W.
      destruct W as (R3 & Ms3 & T17 & T15 & T5 & T1 & Tfr).
      unfold icp_post_mem in Ms3.
                                                                                                                             
      set (rL := irset_left r (ir_left r - k)).
      pose proof (lmemA_left v (mkW s c r) rL M2 C K5 eq_refl eq_refl eq_refl eq_refl Hput) as K6.
      cbn [wset_r w_s w_c w_r] in K6.
      change (ir_left rL) with (ir_left r - k) in K6.
      set (Ma := wbytes M2 (zw (FA + 496)) (Z_to_le_bytes 8 (ir_left r - k))) in *.
      pose proof (lmemA_upd_length v (mkW s c rL) Ma (is_length s - k) C K6 ltac:(subst rL; cbn; lia)) as K7.
      cbn [wset_s w_s w_c w_r] in K7.
      set (s2 := iset_length s (is_length s - k)) in *.
      set (Mb := wbytes Ma (zw (S + 108)) (Z_to_le_bytes 4 (is_length s - k))) in *.
      set (rN := irset_have (irset_next rL (ir_next r + k)) (ir_have r - k)).
      pose proof (lmemA_next v (mkW s2 c rL) rN Mb C K7 eq_refl eq_refl eq_refl eq_refl
                    ltac:(subst rL; cbn; lia)) as K8.
      cbn [wset_r w_s w_c w_r] in K8.
      replace (I0 + ir_next rN) with (I0 + ir_next r + k) in K8 by (subst rN rL; cbn; lia).
      set (Mc := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r + k))) in *.
      set (c2 := CP.copy_c c r k).
      set (r2 := irset_put rN (ir_put r + k)).
      set (Md := wbytes Mc (zw (FA + 464)) (Z_to_le_bytes 8 (P0 + ir_put r + k))).
      assert (HAd : agree_out [(FA + 464, 8)] Mc Md).
      { subst Md. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; zg |].
        intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges].
        cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia. }
      pose proof (ia_d_SP v C HNO) as DSP. unfold sep in DSP.
                                               
      assert (Cbs : forall i, 0 <= i < k ->
                    cell s6a_segs Mc (P0 + ir_put r + 1 * i) 1 (arr_get (ic_input c) (ir_next r + i))).
      { intros i Hi.
        pose proof (memcpy_dst_cells s6a_segs M1 (P0 + ir_put r) bs ltac:(lia) ltac:(rewrite Lbs; lia) i
                      ltac:(rewrite Lbs; lia)) as X.
        assert (EV : bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0)) = arr_get (ic_input c) (ir_next r + i)).
        { subst bs. rewrite (cbytes_nth (arr_get (ic_input c)) (Z.to_nat k) (Z.to_nat i) (ir_next r)) by lia.
          rewrite Z2Nat.id by lia. rewrite Z_to_bv_small; [reflexivity|]. unfold bv_modulus. cbn.
          pose proof (Cinb (ir_next r + i) ltac:(lia)). lia. }
        assert (X' : cell s6a_segs Mo (P0 + ir_put r + 1 * i) 1 (arr_get (ic_input c) (ir_next r + i)))
          by (rewrite <- EV; exact X).
        clear X. rename X' into X.
        pose proof (ia_d_sP v C (P0 + ir_put r + 1 * i) ltac:(lia)) as (_ & Dfi & _).
        assert (X2 : cell s6a_segs M2 (P0 + ir_put r + 1 * i) 1 (arr_get (ic_input c) (ir_next r + i))).
        { eapply cell_agree_out; [exact HA2 | | lia | zg | exact X].
          intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin.
          cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          destruct Hin as [Hin|[Hin|[]]].
          - unfold Callee6a.AM_STK in Hin. clear - Hin Hy DPC Rpl Hk Hi Hput; lia.
          - exact (no_shadow_inS P0 NO (CSP - Callee6a.AM_STK) Callee6a.AM_STK y Am_P AmC4
                     ltac:(unfold Callee6a.AM_STK; lia) ltac:(lia) Hin). }
        subst Mc Mb Ma.
        apply cell_write_other; [| clear - HputP Hi; lia | clear - HputP Hi; zg | clear - HFA; lia | rewrite length_Z_to_le_bytes; clear - HFA; zg
                                 | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - Dfi HFsp; lia].
        apply cell_write_other; [| clear - HputP Hi; lia | clear - HputP Hi; zg | clear - HS; lia | rewrite length_Z_to_le_bytes; clear - HS; zg
                                 | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - DSP Rpl Hk Hi Hput; lia].
        apply cell_write_other; [exact X2 | clear - HputP Hi; lia | clear - HputP Hi; zg | clear - HFA; lia | rewrite length_Z_to_le_bytes; clear - HFA; zg
                                 | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; clear - Dfi HFsp; lia]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.icset_outbuf_facts c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) k))
        as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      assert (K9 : LMEMA v (mkW s2 c2 r2) Md).
      { apply (lmemA_rgen v (mkW s2 c rN) (mkW s2 c2 r2) Mc Md [(FA + 464, 8)] C K8 HAd); cbn [w_s w_c w_r].
        - intros x Hx. subst Md. apply wbytes_grows. exact Hx.
        - subst Md. apply mem_inv_wbytes; [exact (la_inv _ _ _ K8) | lia | rewrite length_Z_to_le_bytes; zg |].
          intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
          apply (la_map_f _ _ _ K8). lia.
        - intros a n H x Hx Hin. cbn [in_franges] in Hin.
          exact (ia_rd_r_lit v C 0 ltac:(lia) a n H x Hx ltac:(cbn [in_franges]; right; exact Hin)).
        - pose proof (la_sh _ _ _ K8) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk8).
          eapply stk_shz0_agree; [exact HAd | | exact Stk8].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
          exact (no_shadow_inS FA (sp - FA) (CSP - IA_CSTK) IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia)
                   ltac:(lia) Hy).
        - reflexivity.
        - subst c2. unfold CP.copy_c. exact E5.
        - intros M0 H. subst c2. unfold CP.copy_c. unfold izsA in *. rewrite E1, E2, E3, E4, E7, E8, E9, E10, E11.
          exact H.
        - subst c2 r2 rN rL. cbn [ir_put irset_left irset_put irset_have irset_next]. unfold CP.copy_c.
          rewrite E6. intros i Hi. rewrite arr_get_blit.
          destruct (Z_lt_le_dec i (ir_put r)) as [Hlo|Hge].
          + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 k) && arr_inb (ic_outbuf c) i) with false
              by (destruct (Z.leb_spec (ir_put r) i); [exfalso; lia | reflexivity]).
            pose proof (la_out _ _ _ K8 i ltac:(cbn; lia)) as X.
            cbn [w_c] in X.
            eapply cell_agree_out; [exact HAd | | lia | zg | exact X].
            intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
            destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
          + replace ((ir_put r <=? i) && (i <? ir_put r + Z.max 0 k) && arr_inb (ic_outbuf c) i) with true.
            2:{ symmetry. unfold arr_inb. rewrite Col. destruct (Z.leb_spec (ir_put r) i); [| exfalso; lia].
                destruct (Z.ltb_spec i (ir_put r + Z.max 0 k)); [| exfalso; lia].
                destruct (Z.leb_spec 0 i); [| exfalso; lia]. destruct (Z.ltb_spec i NO); [reflexivity | exfalso; lia]. }
            pose proof (Cbs (i - ir_put r) ltac:(lia)) as X.
            replace (P0 + ir_put r + 1 * (i - ir_put r)) with (P0 + 1 * i) in X by lia.
            eapply cell_agree_out; [exact HAd | | lia | zg | exact X].
            intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
            destruct Hin as [Hin|[]]. exact (proj1 (proj2 (ia_d_sP v C y ltac:(lia))) ltac:(lia)).
        - subst Md r2. cbn [ir_put irset_put]. replace (P0 + (ir_put r + k)) with (P0 + ir_put r + k) by lia.
          apply cell_write_same; [lia | zg].
        - subst Md. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_nextc _ _ _ K8).
        - subst Md. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_outc _ _ _ K8).
        - subst Md. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_retc _ _ _ K8).
        - subst Md. apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                            | rewrite length_Z_to_le_bytes; zg].
          exact (la_leftc _ _ _ K8). }
      assert (EW : mkW (CP.copy_s s k) c2 (CP.copy_r r k) = mkW s2 c2 r2).
      { rewrite (CP.copy_s_small s k) by lia. rewrite (CP.copy_r_small r k) by lia. subst s2 c2 r2 rN rL.
        destruct r; reflexivity. }
      rewrite EW.
      pose proof (proj1 (LXA_U v _) HX) as HXu.
      pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
      destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
      assert (HX2 : LXA v (mkW s2 c2 r2)).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ _ _ HXu); subst s2 c2 r2 rN rL;
          cbn [is_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_left irset_put
               irset_have irset_next];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | (unfold CP.copy_c; rewrite E11; exact Xmsg)
                   | unfold COPY, HEAD; discriminate | unfold COPY, BAD; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, COPY, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, COPY, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF3 : LFIXA v R3).
      { unfold LFIXA. repeat split.
        all: first [ exact T15 | exact T1 | (iaA_keepr; assumption) ]. }
      destruct (ia_head_entryN v C RNG (mkW s2 c2 r2) R3 _ FP K9 HX2 HF3
                  ltac:(cbn [w_r]; subst r2 rN rL; cbn; rewrite T17; reflexivity)
                  ltac:(cbn [w_r]; subst r2 rN rL; cbn; iaA_keepr; exact V23)
                  ltac:(cbn [w_r]; subst r2 rN rL; cbn; rewrite T5; reflexivity)
                  ltac:(subst s2; cbn [w_s is_mode iset_length]; rewrite Hm; unfold HEAD, COPY, MEM; lia)
                  ltac:(cbn [w_r]; subst r2 rN rL; cbn; lia) ltac:(cbn [w_r]; subst r2 rN rL; cbn; lia))
        as (R4 & M4 & Ms4 & HE4 & MF4).
                                                                                                                
      assert (MFa : MFRAMEAN v (ir_put r) (ir_put r) M M1) by (subst M1; unfold icp_pre_mem; mfw).
      assert (MFb : MFRAMEAN v (ir_put r) (ir_put r + k) M1 Mo).
      { split; [lia|]. split; [intros x Hx; subst Mo; apply wbytes_grows; exact Hx|].
        intros x _ _ _ _ _ _ Ho. subst Mo. apply wbytes_inside; [lia | rewrite Lbs; lia | rewrite Lbs; lia]. }
      assert (MFc : MFRAMEAN v (ir_put r + k) (ir_put r + k) Mo M2).
      { split; [lia|]. split.
        - intros x Hx. apply HG2.
          destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r)) as [L1|L1];
            [| destruct (Z_lt_le_dec (bv_unsigned x) (P0 + ir_put r + k)) as [L2|L2]].
          + subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
          + apply (la_map_P _ _ _ K3). lia.
          + subst Mo. rewrite wbytes_inside in Hx by (rewrite ?Lbs; lia). exact Hx.
        - intros x _ _ N3 N4x _ _ _. apply HA2. unfold StackA.stk_out. cbn [in_franges].
          unfold Callee6a.AM_STK, IA_CSTK in *.
          intros [Hin|[Hin|[]]]; [lia|]. apply N4x.
          unfold shadow_of, SHB, nshz in Hin |- *. rewrite !Z.shiftr_div_pow2 in Hin |- * by lia.
          change (2 ^ 3) with 8 in Hin |- *. rewrite !Z2Nat.id in Hin |- * by (clear - v; Z.div_mod_to_equations; lia).
          clear - Hin CC1 CC3 CHi. Z.div_mod_to_equations. lia. }
      assert (MFd : MFRAMEAN v (ir_put r + k) (ir_put r + k) M2 Md).
      { subst Md Mc Mb Ma.
        eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. mfw. }
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r + k) M M4).
      { eapply MFRAMEAN_trans; [exact MFa|]. eapply MFRAMEAN_trans; [exact MFb|].
        eapply MFRAMEAN_trans; [exact MFc|]. eapply MFRAMEAN_trans; [exact MFd | exact MF4]. }
      exists R4, M4, (pca_arm (is_mode (w_s (mkW s2 c2 r2)))).
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact MS2 |
                eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
      assert (Ep2 : ir_put r2 = ir_put r + k) by (subst r2 rN rL; reflexivity).
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE4|].
        split; [subst s2; split; [reflexivity | split; reflexivity]|]. rewrite Ep2. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. rewrite Ep2. exact MFN.
  Qed.

                                                             
  Lemma copy_coreA : forall s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s <= 65535 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->                                    
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cp1a.icp_A) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_COPY (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_COPY (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL RI CI HM HX HF HV C512 N4.
    rewrite CP.arm_COPY_eq.
    destruct (Z.eq_dec (is_length s) 0) as [L0|L0].
    - rewrite (proj2 (Z.eqb_eq _ _) L0). exact (copy_zeroA v C RNG FP s c r R M Hm L0 RI HM HX HF HV C512).
    - rewrite (proj2 (Z.eqb_neq _ _) L0). rewrite cmin_min.
      pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
      destruct (Z.eqb_spec (Z.min (Z.min (is_length s) (ir_have r)) (ir_left r)) 0) as [K0|K0].
      + exact (copy_leaveA v C RNG FP s c r R M Hm ltac:(lia) ltac:(lia) RI HM HX HF HV C512).
      + exact (copy_callA s c r R M Hm ltac:(lia) ltac:(lia) ltac:(lia) RI CI HM HX HF HV C512 N4).
  Qed.

                                                                                       
  Lemma copyu_coreA : forall s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY_ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s <= 65535 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->                                    
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cp1a.icp_U) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_COPY (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY) c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_COPY (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY) c r)) M'.
  Proof using C FP AMEMCPY.
    intros s c r R M Hm HL RI CI HM HX HF HV C512 N4.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI0 & AmI).
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (Rf : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as Rs. pose proof (ia_fpSs v RNG FP C) as Rsh.
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488.
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None)
      by (intros y Hy; apply (la_map_S _ _ _ HM); lia).
    let hide H := (let T := type of H in change (mhd T) in H) in hide DS6; hide DZS; hide DZF6; hide DSF.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
                                                
    pose proof (icp_copyu M R FA S RNG) as W. iaA_feedq W.
    destruct W as (R1 & Ms1 & Ufr).
    replace (BAD + -14) with COPY in Ms1 by (unfold COPY, BAD; reflexivity).
    pose proof (lmemA_upd_mode v (mkW s c r) M COPY C HM Hput) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HX1 : LXA v (mkW (iset_mode s COPY) c r)).
    { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu);
        cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
        try reflexivity; rewrite ?Hm.
      all: first [ reflexivity | exact Xret | exact Xmsg | unfold COPY_, HEAD; discriminate
                 | unfold COPY_, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, COPY, SYNC; discriminate
                 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, COPY, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
    assert (C512' : cell s6a_segs (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 COPY)) (FA + 512) 8 (Z.shiftr (S + 108) 3)).
    { apply cell_write_other; [exact C512 | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                              | rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                unfold mhd in *; lia]. }
    destruct (copy_coreA (iset_mode s COPY) c r R1 _ ltac:(destruct s; reflexivity)
                ltac:(destruct s; exact HL) RI CI K1 HX1
                ltac:(unfold LFIXA; rewrite !Ufr by reflexivity; exact HF)
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Ufr by reflexivity; exact HV) C512' N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 COPY))) by mfw.
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    - apply (cpa_postA_chain v (mkW s c r) (mkW (iset_mode s COPY) c r) M _ _ R' M' pc' HPOST);
        [split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
    - exact (res_frameN_chain v (mkW s c r) (mkW (iset_mode s COPY) c r) M _ _ M' HFR MFN).
  Qed.
End CpCall.

                                               
Section Arms.
  Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMcF6a.asan_memcpy_run6aM.

  Theorem copy_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_LN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY.                             
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP.
    pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) COPY) with arm_COPY.
    pose proof HP as HP0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C512).
    rewrite <- icp_A_eq.
    exact (copy_coreA v C RNG FP AMEMCPY s c r R M Hm (CP.sinv_copy_length s PS (or_intror Hm)) RI CI
             HM HX HF HV C512 N4).
  Qed.

  Theorem copy_armA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY.                             
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN COPY copy_armA_L). Qed.
                                                                                                  
  Theorem copy_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY.
  Proof. exact (InflArmN6a.arm_stmtA_of_N COPY copy_armA_N). Qed.

  Theorem copyu_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_LN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY_.                             
  Proof using AMEMCPY.
    intros v RNG w R M NPw C FP Hm HE HP.
    pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
    destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) COPY_) with arm_COPY_.
    unfold arm_COPY_. rewrite abind_run, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.set_mode_eq.
    pose proof HP as HP0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP0.
    destruct HE as (HM & HX & HF & HV & C512).
    rewrite <- icp_U_eq.
    exact (copyu_coreA v C RNG FP AMEMCPY s c r R M Hm (CP.sinv_copy_length s PS (or_introl Hm)) RI CI
             HM HX HF HV C512 N4).
  Qed.

  Theorem copyu_armA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY_.                             
  Proof using AMEMCPY. exact (arm_stmtAN_of_LN COPY_ copyu_armA_L). Qed.
                                                                                                  
  Theorem copyu_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.COPY_.
  Proof. exact (InflArmN6a.arm_stmtA_of_N COPY_ copyu_armA_N). Qed.
End Arms.
End FXG.
