                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                   
                                                                                                         
                                                                                            
                                                                                                                   
                 
                                                                                                                  
                                                                                                                   
                                                                                                                   
                                                                                       
                                                                                                              
                                                                                                                 
                                                                                                             
                                                                                                             
                                                                    
                                                                                                                   
                                                                                                               
                                                                                                                   
                                                                                                               
                                                                                                                 
                                                                                                                
                                                                                                           
                                                                                                             
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms InflateGarbBase
  InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS7a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1.

                                                                                                           
Section DecLoopAM.
  Variables (NI NO : Z) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codeptr) (index need : Z -> Z) (NB pcH pcE pcD : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Variables (JS JE JD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs -> bvmap 5 word -> (word -> option byte) -> Prop).
  Local Abbreviation ent h := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (index h)).

  Hypothesis HNI : 0 <= NI < 2 ^ 32.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis HNB : 0 <= NB <= 48.
  Hypothesis Hneed : forall h, 0 <= h -> need (ent h) <= NB.
  Hypothesis CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c.
  Hypothesis STEP_H : forall r Rb Mb, JS r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < NB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 < need (ent (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (pull1 c r))) ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ JS (pull1 c r) R1 M1.
  Hypothesis STEP_E : forall r Rb Mb, JS r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < NB ->
    need (ent (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (pull1 c r))) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcE) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ JE (pull1 c r) R1 M1.
  Hypothesis DRY : forall r Rb Mb, JS r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r = 0 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcD) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ JD r R1 M1.

  Lemma dec_loopAM : forall k r Rb Mb,
    JS r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < need (ent (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r)) -> NB < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 * Z.of_nat k ->
    match (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.PULLBYTE ;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.DECODE_k k p index need)%am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun here w1 => exists r1 R1 M1, w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcE) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ JE r1 R1 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.tcons r r1
        /\ here = ent (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) /\ need here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 < NB + 8
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists r1 R1 M1, w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pcD) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ JD r1 R1 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.tcons r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1 = 0
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 < need (ent (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using HNI HNO HNB Hneed CI STEP_H STEP_E DRY.
    induction k as [|k IH]; intros r Rb Mb HJ HR Hb Hk.
    { exfalso. cbn in Hk. pose proof HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & R11).
      pose proof (Hneed (ir_hold r) ltac:(lia)). lia. }
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.pull_decode_eq.
    pose proof HR as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (Hneed (ir_hold r) ltac:(lia)) as NB0.
    destruct (Z.eqb_spec (ir_have r) 0) as [Hz|Hz].
    - destruct (DRY r Rb Mb HJ HR Hz) as (R1 & M1 & Hms & HL).
      exists r, R1, M1. split; [reflexivity|]. split; [exact Hms|]. split; [exact HL|]. split; [exact HR|].
      split; [apply same5_refl|]. split; [apply tcons_refl|]. split; [exact Hz | exact Hb].
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1_RINV NI NO s c r HNI HNO HR CI ltac:(lia) ltac:(lia)) as [Ep HR1].
      rewrite Ep.
      assert (S5 : same5 r (pull1 c r)) by (repeat split; reflexivity).
      assert (T5 : tcons r (pull1 c r)) by (unfold tcons; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_bits ir_have]; lia).
      assert (Hh1 : 0 <= ir_hold (pull1 c r)).
      { cbn. pose proof CI as (Cil & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
        pose proof (Cinb (ir_next r) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia)). nia. }
      pose proof (Hneed (ir_hold (pull1 c r)) Hh1) as NB1.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.DECODE_k_S. change (ir_bits (pull1 c r)) with (ir_bits r + 8).
      destruct (Z.leb_spec (need (ent (ir_hold (pull1 c r)))) (ir_bits r + 8)) as [LE|GT].
      + destruct (STEP_E r Rb Mb HJ HR ltac:(lia) ltac:(lia) LE) as (R1 & M1 & Hms1 & HJ1).
        exists (pull1 c r), R1, M1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HJ1|].
        split; [exact HR1|]. split; [exact S5|]. split; [exact T5|]. split; [reflexivity|].
        change (ir_bits (pull1 c r)) with (ir_bits r + 8). lia.
      + destruct (STEP_H r Rb Mb HJ HR ltac:(lia) ltac:(lia) GT) as (R1 & M1 & Hms1 & HJ1).
        specialize (IH (pull1 c r) R1 M1 HJ1 HR1 ltac:(change (ir_bits (pull1 c r)) with (ir_bits r + 8); lia)
                       ltac:(change (ir_bits (pull1 c r)) with (ir_bits r + 8); cbn [Z.of_nat] in Hk |- *; lia)).
        destruct ((PULLBYTE ;; DECODE_k k p index need)%am (mkW s c (pull1 c r))) as [here w2 | w2 | rc w2];
          [| | exact IH].
        * destruct IH as (r2 & R2 & M2 & -> & Hms2 & HJ2 & HR2 & S2 & T2 & E2 & B2). exists r2, R2, M2.
          split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
          split; [exact HJ2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact (tcons_trans _ _ _ T5 T2)|].
          split; [exact E2 | exact B2].
        * destruct IH as (r2 & R2 & M2 & -> & Hms2 & HL2 & HR2 & S2 & T2 & Z2 & B2). exists r2, R2, M2.
          split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
          split; [exact HL2|]. split; [exact HR2|].
          split; [exact (same5_trans _ _ _ S5 S2)|]. split; [exact (tcons_trans _ _ _ T5 T2)|].
          split; [exact Z2 | exact B2].
  Qed.
End DecLoopAM.

                                      
Section Loop2.
  Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Rk : bvmap 5 word).
  Variables (FA ZP A n i I0 NI NO np1 hv1 bits1 retu : Z) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codeptr) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall).
  Variable MI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs -> (word -> option byte) -> Prop.
  Local Abbreviation lc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p i).
  Hypothesis K30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc).
  Hypothesis K19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val lc).
  Hypothesis K20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op lc)).
  Hypothesis K16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw A.
  Hypothesis K17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
  Hypothesis K9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis K21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
                                                                                    
  Hypothesis K28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw np1.
  Hypothesis K6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hv1.
  Hypothesis K7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (8 * hv1).
  Hypothesis K5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits1.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op lc <= 15.
  Hypothesis Hbo : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op lc <= 15.
  Hypothesis HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47.
  Hypothesis HNI : 0 < NI < 2 ^ 31.
  Hypothesis HNO : 0 <= NO < 2 ^ 32.
  Hypothesis Hb1 : 0 <= bits1 < 64.
  Hypothesis Hh1 : 0 <= hv1 < 2 ^ 31.
  Hypothesis Hnx1 : 0 <= np1 /\ np1 + hv1 < 2 ^ 63.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.CINV NI NO c.
  Hypothesis HNEED2 : forall h, 0 <= h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h)) <= 15.
  Hypothesis HIX2 : forall h, 0 <= h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h < n.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng A (4 * n).
  Hypothesis DAF : A + 4 * n <= FA \/ FA + 544 <= A.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis RI : 0 < NI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG I0 NI.
  Hypothesis RIsh : 0 < NI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of I0) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz I0 NI)).
  Hypothesis RA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A (4 * n).
  Hypothesis RAsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).

                                                               
  Definition mi2_facts (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Mb : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A 4 4 n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb A (4 * n)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb I0 1 1 NI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb I0 NI
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r)
    /\ (forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb ZP 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 264) 8 retu
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis MI_facts : forall r Mb, MI r Mb -> mi2_facts r Mb.
  Hypothesis MI_step : forall r Mb, MI r Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r ->
    MI (pull1 c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r + 1))).

  Definition ia2_frame (Rb : bvmap 5 word) : Prop :=
    forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 22; 23; 25; 26; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk q.
                                                      
  Definition IJS2 (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r = bits1 + 8 * hv1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + bits1 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)
    /\ ia2_frame Rb /\ MI r Mb.
                                      
  Definition IJE2 (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r = bits1 + 8 * hv1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + bits1 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r))) / 2 ^ 8)
    /\ ia2_frame Rb /\ MI r Mb.
                                                                                                                     
  Definition IJD2 (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Rb : bvmap 5 word) (Mb : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw retu /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 12; 13; 14; 17; 22; 23; 25; 26; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rk q)
    /\ exists M0, MI r M0 /\ Mb = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS7a.ia2_dry_mem M0 FA np1 hv1.

  Local Ltac open_ijs2 HJ :=
    destruct HJ as (N4 & J14 & J11 & J25 & J23 & J22 & JF & HMI); unfold ia2_frame in JF.
  Local Ltac kreg JF K := rewrite JF; [exact K | reflexivity].
                                                                                     
  Local Ltac turn_side X :=
    lazymatch goal with
    | |- @ex _ _ => idtac
    | |- _ =>
      first [ exact X | eassumption
            | exact (RI ltac:(lia))
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS3a.ia_sh_rng RNG I0 NI (RIsh ltac:(lia)) ltac:(lia) ltac:(lia))
            | lia
            | match goal with |- ?G => idtac "LEFT-TURN2" G end; fail ]
    end.

  Lemma ia2_turn : forall r Rb Mb, IJS2 r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < 30 ->
    forall hit : bool,
    (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (pull1 c r)))) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8
     else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (pull1 c r))))) ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if hit then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2)) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (if hit then IJE2 (pull1 c r) R1 M1 else IJS2 (pull1 c r) R1 M1).
  Proof.
    intros r Rb Mb HJ HR Hh Hb hit Ht. open_ijs2 HJ.
    pose proof HR as (R1' & R2' & R3' & _ & _ & _ & _ & _ & _ & R10' & R11').
    pose proof CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cinb & _).
    pose proof (Cinb (ir_next r) ltac:(lia)) as Hby.
    destruct (MI_facts r Mb HMI) as (TABm & ZAm & INm & SHIm & C536m & W536m & ZZm & C264m & C416m).
    pose proof (INm (ir_next r) ltac:(lia)) as Cby. replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cby by lia.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_hold ir_next ir_have ir_bits] in Ht |- *.
    pose proof (code_bits_range lc) as Rcb.
    assert (H30 : getr Rb 30 = zw (code_bits lc)) by kreg JF K30.
    assert (H19 : getr Rb 19 = zw (code_val lc)) by kreg JF K19.
    assert (H20 : getr Rb 20 = zw (Z.ones (code_bits lc + code_op lc))) by kreg JF K20.
    assert (H16 : getr Rb 16 = zw A) by kreg JF K16.
    assert (H17 : getr Rb 17 = zw 1) by kreg JF K17.
    assert (H9 : getr Rb 9 = zw FA) by kreg JF K9.
    assert (HSB : getr Rb 21 = zw SHB) by kreg JF K21.
    assert (H22 : getr Rb 22 = zw (code_bits lc + bits1 - ir_bits r + 64 + -64))
      by (rewrite J22; f_equal; lia).
    pose proof (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia)).
    assert (Hix : ls_idx2 lc (ir_hold r + arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r) < n)
      by (apply HIX2; nia).
    edestruct (@ia2_pull fx Mb Rb FA A n i (ir_hold r) (ir_bits r) (I0 + ir_next r) (ir_have r)
                 (arr_get (ic_input c) (ir_next r)) I0 NI (code_bits lc + bits1 - ir_bits r + 64) (code_at s p) RNG)
      with (hit := hit)
      as (R1 & Hms & Q23 & Q25 & Q14 & Q11 & Q22 & Q12 & Q26 & Qf).
    42: turn_side Ht. 41: turn_side Ht. 40: turn_side Ht. 39: turn_side Ht. 38: turn_side Ht. 37: turn_side Ht. 36: turn_side Ht. 35: turn_side Ht. 34: turn_side Ht. 33: turn_side Ht. 32: turn_side Ht. 31: turn_side Ht. 30: turn_side Ht. 29: turn_side Ht. 28: turn_side Ht. 27: turn_side Ht. 26: turn_side Ht. 25: turn_side Ht. 24: turn_side Ht. 23: turn_side Ht. 22: turn_side Ht. 21: turn_side Ht. 20: turn_side Ht. 19: turn_side Ht. 18: turn_side Ht. 17: turn_side Ht. 16: turn_side Ht. 15: turn_side Ht. 14: turn_side Ht. 13: turn_side Ht. 12: turn_side Ht. 11: turn_side Ht. 10: turn_side Ht. 9: turn_side Ht. 8: turn_side Ht. 7: turn_side Ht. 6: turn_side Ht. 5: turn_side Ht. 4: turn_side Ht. 3: turn_side Ht. 2: turn_side Ht. 1: turn_side Ht.
    unfold ia2_pull_mem in Hms.
    exists R1, (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r + 1))). split; [exact Hms|].
    pose proof (MI_step r Mb HMI HR Hh) as HMI1.
    destruct hit.
    - unfold IJE2; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [exact Q14|]. split; [rewrite Q11; f_equal; lia|]. split; [exact Q25|].
      split; [exact Q23|]. split; [rewrite Q22; f_equal; lia|]. split; [exact Q12|]. split; [exact Q26|].
      split; [intros q Hq; rewrite Qf by exact Hq; exact (JF q Hq) | exact HMI1].
    - unfold IJS2; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_hold ir_next ir_have ir_bits].
      split; [lia|]. split; [exact Q14|]. split; [rewrite Q11; f_equal; lia|]. split; [exact Q25|].
      split; [exact Q23|]. split; [rewrite Q22; f_equal; lia|].
      split; [intros q Hq; rewrite Qf by exact Hq; exact (JF q Hq) | exact HMI1].
  Qed.

                                                              
  Lemma ia2_D : forall r Rb Mb, IJS2 r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r = 0 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) /\ IJD2 r R1 M1.
  Proof.
    intros r Rb Mb HJ HR Hz. open_ijs2 HJ.
    destruct (MI_facts r Mb HMI) as (TABm & ZAm & INm & SHIm & C536m & W536m & ZZm & C264m & C416m).
    assert (H9 : getr Rb 9 = zw FA) by kreg JF K9.
    assert (H28 : getr Rb 28 = zw np1) by kreg JF K28.
    assert (H6 : getr Rb 6 = zw hv1) by kreg JF K6.
    assert (H7 : getr Rb 7 = zw (8 * hv1)) by kreg JF K7.
    assert (H5 : getr Rb 5 = zw bits1) by kreg JF K5.
    assert (H14 : getr Rb 14 = zw 0) by (rewrite J14, Hz; reflexivity).
    edestruct (@ia2_dry fx Mb Rb FA ZP np1 hv1 bits1 retu RNG) as (R1 & Hms & Q5 & Q17 & Q26 & Qf).
    all: turn_side H14.
    exists R1, (ia2_dry_mem Mb FA np1 hv1). split; [exact Hms|]. unfold IJD2.
    split; [rewrite Q5; f_equal; lia|]. split; [exact Q17|]. split; [exact Q26|].
    split; [rewrite Qf by reflexivity; exact J23|].
    split; [|exists Mb; split; [exact HMI | reflexivity]].
    intros q Hq. rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
    apply JF. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

  Local Abbreviation need2 := (fun here => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)).

  Lemma ia2_need : forall h, 0 <= h -> need2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h)) <= 30.
  Proof.
    intros h Hh. cbv beta. pose proof (HNEED2 h Hh). pose proof (code_bits_range (code_at s p (ls_idx2 lc h))).
    pose proof (code_bits_range lc). rewrite wrap32_id by lia. lia.
  Qed.

                                                                             
  Lemma ia_len2_loop : forall k r Rb Mb, IJS2 r Rb Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < need2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r))) -> 30 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r + 8 * Z.of_nat k ->
    match (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.PULLBYTE ;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.DECODE_k k p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc) need2)%am (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun here w1 => exists r1 R1 M1, w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ IJE2 r1 R1 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.tcons r r1
        /\ here = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) /\ need2 here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 < 30 + 8
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists r1 R1 M1, w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_H2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ IJD2 r1 R1 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.tcons r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1 = 0
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 < need2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof.
    apply (dec_loopAM NI NO s c p (ls_idx2 lc) need2 30 ials_H2 ials_C2 InflCtx6a.pca_leave RNG IJS2 IJE2 IJD2
             ltac:(lia) HNO ltac:(lia) ia2_need CI).
    - intros r Rb Mb HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range lc); lia).
      exact (ia2_turn r Rb Mb HJ HR Hh Hb false Ht).
    - intros r Rb Mb HJ HR Hh Hb Ht. cbv beta in Ht. rewrite wrap32_id in Ht
        by (pose proof (code_bits_range (code_at s p (ls_idx2 lc (ir_hold (pull1 c r))))); pose proof (code_bits_range lc); lia).
      exact (ia2_turn r Rb Mb HJ HR Hh Hb true Ht).
    - exact ia2_D.
  Qed.
End Loop2.
End FXG.
