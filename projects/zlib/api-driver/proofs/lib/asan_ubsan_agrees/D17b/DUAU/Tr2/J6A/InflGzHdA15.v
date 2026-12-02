                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                                                         
                                                                                                                                                                                                                       
                                                                                   
                                                                                                                                                                                            
                                                                                                                              
                                                                                                                                                                                                    
                                                                                                               
                                                                                                                       
                                                                                                                    
                                                                                                                 
                                                                                                                  
                                                                                                                 
                            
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
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA14.
              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                
Lemma wrap_odd : forall wrap, 0 < wrap < 8 -> Z.land wrap 1 <> 0 -> wrap = 1 \/ wrap = 3 \/ wrap = 5 \/ wrap = 7.
Proof.
  intros wrap Hw W1.
  assert (E : wrap = 1 \/ wrap = 2 \/ wrap = 3 \/ wrap = 4 \/ wrap = 5 \/ wrap = 6 \/ wrap = 7) by lia.
  destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]]; first [lia | exfalso; apply W1; reflexivity].
Qed.

Theorem arm_HEAD_simAT_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD.
Proof.
  unfold InflArmN6a.arm_stmtA0TN. intros v RNG w R M NPw T HD0 C FP Hm HE PI.
  pose proof NPw as N4. unfold InflArmN6a.NPA in N4.                 
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_HEAD (ca_flush v) (mkW s c r) Hm).
                                                                                                                
                                                                                                                
                                                                                                                  
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof HX as (X1 & _). cbn [w_s] in X1.
  destruct (Z.eq_dec (is_wrap s) 0) as [W0|W0].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.arm_HEAD_raw s c r W0). exact (hd_rawP v C RNG FP s c r R M HE PI W0 N4). }
  assert (Hw : 0 < is_wrap s < 8) by lia.
  destruct (ihd_nb v C RNG FP s c r R M HM HF HV RG W0 ltac:(lia) H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR & HMw)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.arm_HEAD_leave s c r (mkW s c r1) Hw HN).
       exact (hd_leaveP v C RNG s c r r1 R M R1 HE MS1 LR HMw Ep Eo Er Ei El). }
  pose proof HH as (_ & _ & _ & _ & _ & _ & _ & RG1 & B16).
  pose proof RG1 as (_ & _ & _ & Rb & Rhold & _). cbn [w_r] in B16, Rb, Rhold.
                       
  assert (GZ : (Z.land (is_wrap s) 2 <> 0 /\ ir_hold r1 = 35615) \/ (Z.land (is_wrap s) 2 = 0 \/ ir_hold r1 <> 35615)).
  { destruct (Z.eq_dec (Z.land (is_wrap s) 2) 0) as [W2|W2]; [right; left; exact W2|].
    destruct (Z.eq_dec (ir_hold r1) 35615) as [Hg|Hg]; [left; split; assumption | right; right; exact Hg]. }
  destruct GZ as [(W2 & Hg) | Hng].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.arm_HEAD_gz s c r r1 Hw W2 HN Hg).
    exact (hd_gzP v C RNG FP s c r r1 R M R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El). }
                                            
  destruct (Z.eq_dec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.arm_HEAD_bad0 s c r r1 Hw W1 Hng HN).
    exact (hd_bhP v C RNG FP s c r r1 R M R1 HD0 HE Hw (or_introl W1) Hng MS1 HH Ep Eo Er Ei El). }
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.arm_HEAD_run s c r s c r1 (wrap_odd _ Hw W1) Hng HN eq_refl ltac:(lia) Rhold).
  cbv beta zeta delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.head_B]. cbn [w_s w_c w_r].
  destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (ir_hold r1) mod 31) 0) as [Hd|Hd]; cbn [negb].
  2: { exact (hd_bhP v C RNG FP s c r r1 R M R1 HD0 HE Hw (or_intror Hd) Hng MS1 HH Ep Eo Er Ei El). }
  destruct (Z.eqb_spec (ir_hold r1 mod 2 ^ 4) 8) as [Hm8|Hm8]; cbn [negb].
  2: { exact (hd_mbadP v C RNG FP s c r r1 R M R1 HD0 HE Hw W1 Hd Hm8 Hng MS1 HH Ep Eo Er Ei El). }
                                                                                                                
                                                            
  destruct (Z.ltb_spec 15 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as [L|L]; cbn [orb].
  - exact (hd_wbadP v C RNG FP s c r r1 R M R1 HD0 HE Hw W1 Hd Hm8 L Hng MS1 HH Ep Eo Er Ei El).
  - destruct (Z.eqb_spec (is_wbits s) 0) as [Z0|Z0]; cbn [negb andb].
    + pose proof (hd_okP v C RNG FP s c r r1 R M R1 HD0 HE Hw W1 Hd Hm8 L (or_introl Z0) Hng MS1 HH Ep Eo Er Ei El) as K.
      rewrite (proj2 (Z.eqb_eq _ _) Z0) in K. exact K.
    + destruct (Z.ltb_spec (is_wbits s) (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as [L2|L2].
      * exact (hd_wbad2P v C RNG FP s c r r1 R M R1 HD0 HE Hw W1 Hd Hm8 L Z0 L2 Hng MS1 HH Ep Eo Er Ei El).
      * pose proof (hd_okP v C RNG FP s c r r1 R M R1 HD0 HE Hw W1 Hd Hm8 L (or_intror L2) Hng MS1 HH Ep Eo Er Ei El) as K.
        rewrite (proj2 (Z.eqb_neq _ _) Z0) in K. exact K.
Qed.
                                                                                                
Theorem arm_HEAD_simAT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.arm_stmtA0T OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD.
Proof. exact (InflArmN6a.arm_stmtA0T_of_N HEAD arm_HEAD_simAT_N). Qed.
End FXG.
