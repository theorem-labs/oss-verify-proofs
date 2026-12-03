                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                   
                                                                                                                   
                                                                                                            
                                                         
                                                                       
                                                                                      
                                                                                                                   
                                                            
                                                                                                             
                                                                                                           
                                                                                                                 
                                                                                                      
                                                                                                            
                                                                                                                
                                                                                                               
                                                                                                        
                                                                                                              
                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Len3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenL2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1.

                                                                                                            
                             
Local Ltac feed W tac :=
  repeat (let T := type of W in
          lazymatch T with
          | ?A -> ?B =>
              let HA := fresh "HA" in
              assert (HA : A) by (first [tac | idtac "FEED-LEFT" A; fail 1]);
              specialize (W HA); clear HA
          end).
Local Ltac sd :=
  first [ eassumption | lia | apply Z.mod_pos_bound; lia | (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia) ].
                                            
Local Ltac cwo Cx :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [exact Cx | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia].

Section L2.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation SHK := ((S + 7164) / 2 ^ 3 + 2147450880).

  Hypothesis KBACK : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 x)).
  Hypothesis KLEN : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 x)).
                                                                        
  Hypothesis KNEXT : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (r' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (Mb : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r w r') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r'))).

  Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

                                                                           
  Definition L2REG (r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (here : Z) (R0 R2 : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r2 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SHK
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30; 31]%bv
                  = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).

  Lemma op_term_of : forall op, 0 <= op < 256 -> (negb (op =? 0) && (Z.land op 240 =? 0)) = false ->
    op = 0 \/ 16 <= op.
  Proof.
    intros op Hop H. destruct (Z.eqb_spec op 0) as [E|E]; [left; exact E|right].
    destruct (Z.lt_ge_cases op 16) as [L|L]; [|exact L]. exfalso.
    assert (E' : op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9 \/ op = 10
                 \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
    destruct E' as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]]; discriminate H.
  Qed.

                        
  Lemma len2A_term : forall s c r0 r1 R0 Rb Mb here,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r0 r1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r0) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.LFIXA7 v R0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 SHK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenA1a.L1REG v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) r1 here R0 Rb ->
    here = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 ->
    (negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here =? 0) && (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 240 =? 0)) = false ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1)
      = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_res here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1
    /\ exists R2,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iat_mem Mb FA (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1)) S here 0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
         /\ L2REG r1 here R0 R2
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)) c r1)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iat_mem Mb FA (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1)) S here 0).
  Proof using C FP KBACK KLEN KNEXT.
    intros s c r0 r1 R0 Rb Mb here HD RI1 RI0 S5 HM HF C512 C320 HL Eh Hb Hop.
    split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1_term; exact Hop|].
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & _).
    pose proof RI1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    unfold LFIXA7 in HF. destruct HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    destruct HL as (L28 & L11 & L31 & L6 & L7 & L5 & L15 & L23 & L30 & L12 & L29 & L16 & L17 & L19 & LF).
    destruct S5 as (S5a & S5b & S5c & S5d & S5e).
    pose proof (code_op_range here) as Hopr. pose proof (code_val_range here) as Hvr.
    pose proof (code_bits_range here) as Hbr.
    pose proof (op_term_of (code_op here) Hopr Hop) as Hop'.
    assert (H9 : getr Rb 9 = zw FA) by (rewrite LF by reflexivity; exact F9).
    assert (H21 : getr Rb 21 = zw SHB) by (rewrite LF by reflexivity; exact F21).
    assert (W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None)
      by (intros x Hx; apply WW; left; lia).
    pose proof (@iadec_term fx Mb Rb FA here (I0 + ir_next r1) (ir_have r1) RNG) as DT. feed DT sd.
    destruct DT as (R1 & Ms1 & T26 & T14 & T13 & Tf).
    unfold iat_mem in *.
    set (mt := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    assert (Rput : 0 <= ir_put r0 <= NO) by lia.
    pose proof (KNEXT (mkW (iset_back s 0) c r0) r1 Mb C HM S5a S5d S5e S5b Rput) as HMt.
    cbn [wset_r w_s w_c w_r] in HMt. fold mt in HMt.
    pose proof (ia_open v RNG _ mt C FP HMt) as OP1.
    destruct OP1 as [_ _ _ _ _ _ _ _ _ ZS1 _ FS1 WW1 _ _ _ _ _].
    assert (C216 : cell s6a_segs mt (FA + 216) 8 (S + 7164)) by fsl FS1.
    assert (C520 : cell s6a_segs mt (FA + 520) 8 (S + 108)) by fsl FS1.
    assert (C320t : cell s6a_segs mt (FA + 320) 8 SHK) by (subst mt; cwo C320).
    assert (C512t : cell s6a_segs mt (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst mt; cwo C512).
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX mt S _ _ (la_sc _ _ _ HMt)) as CB.
    cbn [is_back iset_head iset_back w_s] in CB.
    assert (W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> mt x <> None)
      by (intros x Hx; apply WW1; right; left; lia).
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> mt x <> None)
      by (intros x Hx; apply WW1; right; left; lia).
    assert (J9 : getr R1 9 = zw FA) by (rewrite Tf by reflexivity; exact H9).
    assert (J21 : getr R1 21 = zw SHB) by (rewrite Tf by reflexivity; exact H21).
    assert (J12 : getr R1 12 = zw (InflA_Di1a.here_w here)) by (rewrite Tf by reflexivity; exact L12).
    assert (J15 : getr R1 15 = zw (ir_bits r1)) by (rewrite Tf by reflexivity; exact L15).
    assert (J23 : getr R1 23 = zw (ir_hold r1)) by (rewrite Tf by reflexivity; exact L23).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    pose proof (@iajoin fx mt R1 FA S here (ir_hold r1) (ir_bits r1) (ir_have r1) 0 RNG) as JN. feed JN sd.
    destruct JN as (R2 & Ms2 & N23 & N5 & N17 & N12 & N11 & N6 & Nf).
    exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split.
    - unfold L2REG.
      split; [rewrite Nf by reflexivity; exact T13|]. split; [rewrite Nf by reflexivity; exact T14|].
      split; [exact N17|]. split; [rewrite N23, Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [exact N5|]. split; [exact N12|]. split; [exact N6|].
      intros q Hq. rewrite Nf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite Tf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply LF. eapply reg_in_sub; [| exact Hq]; reflexivity.
    - unfold iajn_mem. rewrite (szwrap32_small 0) by lia.
      pose proof (KBACK (mkW (iset_back s 0) c r1) mt (0 + code_bits here) C HMt ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s] in K1.
      exact (KLEN (mkW (iset_back (iset_back s 0) (0 + code_bits here)) c r1) _ (code_val here) C K1
               ltac:(cbn [w_r]; lia)).
  Qed.

                                                     
  Lemma link_facts : forall s i, (exists ext, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.tab_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) ext = true
                                              /\ ext <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)) ->
    0 <= i < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) i) <= 15 ->
    let lc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) i in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op lc <= 15
    /\ (forall h, 0 <= h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h)) <= 15 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc
                         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)
                         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS (15 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits lc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym2p.ls_idx2 lc h)) = true).
  Proof.
    intros s i (ext & TL & Hext) Hi Hop lc. subst lc. rewrite !code_at_cat in *.
    destruct (tab_root_entry LENS _ _ _ i TL Hi) as (B & R1 & R2 & [(L & _) | (L & Bl & Vl & Xl & SUB)]).
    { apply is_linkop_false in L. lia. }
    split; [exact Bl|]. split; [lia|].
    intros h Hh. pose proof (shiftr_BITSv_sub h (code_bits (cat (is_codes s) (is_lencode s) i))
                               (code_op (cat (is_codes s) (is_lencode s) i)) ltac:(lia) ltac:(lia)) as J.
    destruct (SUB _ J) as (_ & TM). unfold ls_idx2. rewrite !code_at_cat.
    pose proof (term_ok_bits _ _ _ TM) as K. rewrite Bl in K, J, TM |- *.
    split; [lia|]. split; [lia | exact TM].
  Qed.

                                                                                       
  Lemma link_op_of : forall s i, (exists ext, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.tab_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) ext = true
                                              /\ ext <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)) ->
    0 <= i < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s ->
    (negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) i) =? 0) && (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) i)) 240 =? 0))
      = true ->
    1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) i) <= 15.
  Proof.
    intros s i (ext & TL & Hext) Hi H. rewrite code_at_cat in *.
    apply andb_prop in H as (H1 & H2). apply negb_true_iff, Z.eqb_neq in H1. apply Z.eqb_eq in H2.
    destruct (tab_root_entry LENS _ _ _ i TL Hi) as (_ & Rt & _ & [(L & TM) | (L & _)]); [|lia].
    exfalso. destruct (term_ok_LENS _ _ TM) as (_ & [(O0 & _) | [(O16 & _) | (O64 & _)]]).
    - exact (H1 O0).
    - pose proof (op_base_tests _ (conj (proj1 O16) (proj2 O16))) as (_ & _ & _ & E & _). congruence.
    - exact (land64_240 _ O64 H2).
  Qed.

                                                                                                             
                                                                                                             
  Lemma len2A_end : forall s c r2 R0 Rb Mb here here2 tb b4,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r2) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.LFIXA7 v R0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 SHK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w here / 2 ^ 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w here2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w here2 / 2 ^ 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (tb + -64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r2) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30; 31]%bv
               = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q) ->
    0 <= tb < 2 ^ 8 -> 0 <= b4 < 2 ^ 16 -> b4 - (tb + -64) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r2 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here ->
    1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here2 <= 15 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r2 ->
    exists R2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS6a.ials_C2) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS8a.iaend2_mem Mb S here) S here2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ L2REG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) here2 R0 R2
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here))
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here2)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here2)) c r2)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS8a.iaend2_mem Mb S here) S here2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)).
  Proof using C FP KBACK KLEN.
    intros s c r2 R0 Rb Mb here here2 tb b4 RI2 HM HF C512 C320 G30 G29 G12 G26 G15 G22 G23 G14 GF
           Htb Hb4 Heq Hcb Hcb2 Hsum.
    pose proof RI2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_open v RNG _ Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] _ DSF _ _ AmF AmS _ ZS _ FS WW Rf Rs Rsh _ _].
    unfold LFIXA7 in HF. destruct HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    assert (C216 : cell s6a_segs Mb (FA + 216) 8 (S + 7164)) by fsl FS.
    assert (H9 : getr Rb 9 = zw FA) by (rewrite GF by reflexivity; exact F9).
    assert (H21 : getr Rb 21 = zw SHB) by (rewrite GF by reflexivity; exact F21).
    pose proof (code_val_range here2) as Hv2. pose proof (code_bits_range here2) as Hb2.
    assert (Hh64 : 0 <= ir_hold r2 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r2)); [lia | apply Z.pow_le_mono_r; lia]).
    assert (WBm : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    pose proof (@iaend2 fx Mb Rb FA S here here2 (ir_hold r2) b4 tb RNG) as E2. feed E2 sd.
    destruct E2 as (R1 & Ms1 & Q15 & Q13 & Q23 & Qf).
    unfold iaend2_mem in *.
    set (e2 := wbytes Mb (zw (S + 7164)) (Z_to_le_bytes 4 (code_bits here))) in *.
    pose proof (KBACK (mkW (iset_back s 0) c r2) Mb (code_bits here) C HM ltac:(cbn [w_r]; lia)) as HM1.
    cbn [wset_s w_s] in HM1. fold e2 in HM1.
    pose proof (ia_open v RNG _ e2 C FP HM1) as OP1.
    destruct OP1 as [_ _ _ _ _ _ _ _ _ ZS1 _ FS1 WW1 _ _ _ _ _].
    assert (C216' : cell s6a_segs e2 (FA + 216) 8 (S + 7164)) by fsl FS1.
    assert (C520' : cell s6a_segs e2 (FA + 520) 8 (S + 108)) by fsl FS1.
    assert (C320' : cell s6a_segs e2 (FA + 320) 8 SHK) by (subst e2; cwo C320).
    assert (C512' : cell s6a_segs e2 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst e2; cwo C512).
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX e2 S _ _ (la_sc _ _ _ HM1)) as CB1.
    cbn [is_back iset_head iset_back w_s] in CB1.
    assert (W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> e2 x <> None)
      by (intros x Hx; apply WW1; right; left; lia).
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> e2 x <> None)
      by (intros x Hx; apply WW1; right; left; lia).
    assert (J9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact H9).
    assert (J21 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact H21).
    assert (J26 : getr R1 26 = zw (InflA_Di1a.here_w here2 / 2 ^ 8)) by (rewrite Qf by reflexivity; exact G26).
    assert (J12 : getr R1 12 = zw (InflA_Di1a.here_w here2)) by (rewrite Qf by reflexivity; exact G12).
    assert (J14 : getr R1 14 = zw (ir_have r2)) by (rewrite Qf by reflexivity; exact G14).
    assert (Hhd : 0 <= ir_hold r2 / 2 ^ code_bits here < 2 ^ 64).
    { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
      apply (Z.le_lt_trans _ (ir_hold r2)); [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|] | lia].
      pose proof (Z.pow_pos_nonneg 2 (code_bits here) ltac:(lia) ltac:(lia)) as HP2.
      assert (HH0 : 0 <= ir_hold r2) by lia. clear - HP2 HH0. nia. }
    pose proof (@iajoin fx e2 R1 FA S here2 (ir_hold r2 / 2 ^ code_bits here) (b4 - (tb + -64)) (ir_have r2)
                  (code_bits here) RNG) as JN.
    feed JN sd.
    destruct JN as (R2 & Ms2 & N23 & N5 & N17 & N12 & N11 & N6 & Nf).
    exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split.
    - unfold L2REG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop; cbn [ir_next ir_have ir_hold ir_bits irset_bits irset_hold].
      split; [rewrite Nf by reflexivity; exact Q13|]. split; [rewrite Nf by reflexivity; exact J14|].
      split; [exact N17|]. split; [rewrite N23, !Z.shiftr_div_pow2 by lia; reflexivity|].
      split; [rewrite N5, wrap32_id by lia; f_equal; lia|]. split; [exact N12|]. split; [exact N6|].
      intros q Hq. rewrite Nf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity). apply GF. exact Hq.
    - unfold iajn_mem. rewrite (szwrap32_small (code_bits here)) by lia.
      pose proof (KBACK (mkW (iset_back (iset_back s 0) (code_bits here)) c r2) e2 (code_bits here + code_bits here2)
                    C HM1 ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s] in K1.
      exact (KLEN (mkW (iset_back (iset_back (iset_back s 0) (code_bits here)) (code_bits here + code_bits here2)) c r2)
               _ (code_val here2) C K1 ltac:(cbn [w_r]; lia)).
  Qed.

                                                                                               
  Lemma len2A_link : forall (Q : (word -> option byte) -> Prop) s c r0 r1 R0 Rb Mb here,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r0 r1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r0) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.LFIXA7 v R0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 320) 8 SHK ->
    Q Mb -> (forall Mm x, Q Mm -> Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenA1a.L1REG v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) r1 here R0 Rb ->
    here = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 ->
    (negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here =? 0) && (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op here) 240 =? 0)) = true ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.DECODE2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0)) here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun here2 w2 => exists r2 M1, w2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r2
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1)
             = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_res here2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here))
        /\ Q M1
        /\ (exists R2,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS8a.iaend2_mem M1 S here) S here2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              /\ L2REG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)) here2 R0 R2
              /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here))
                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here2)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here2)) c r2)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.iajn_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS8a.iaend2_mem M1 S here) S here2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r0 r2
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS (15 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) here2 = true /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r2
        /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r2
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w2 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) here (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w2
        /\ exists R2 M2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave w2 R2 M2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r0 /\ Q M2
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP KBACK KLEN KNEXT.
    intros Q s c r0 r1 R0 Rb Mb here Hmode HD RI1 RI0 S5 HM HX HF C512 C320 HQ QW HL Eh Hb Hop N41.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & TLx & Hlofs & _).
    pose proof TLx as (extL & TL & HextL).
    pose proof RI1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF _ _ AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by (pose proof (Z.pow_pos_nonneg 2 (is_lenbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW (iset_back s 0) c r0) Mb (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    assert (TABc : cells s6a_segs Mb (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    pose proof (ia_tab_sh v C RNG (mkW (iset_back s 0) c r0) Mb (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & _).
    pose proof HF as HF0.
    unfold LFIXA7 in HF. destruct HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    destruct HL as (L28 & L11 & L31 & L6 & L7 & L5 & L15 & L23 & L30 & L12 & L29 & L16 & L17 & L19 & LF).
    cbn [is_lencode is_lenbits iset_back] in L16, L19.
    pose proof S5 as (S5a & S5b & S5c & S5d & S5e).
    set (s1 := iset_back s 0) in *.
    set (i := BITSv (ir_hold r1) (is_lenbits s)) in *.
    assert (Hi2 : 0 <= i < 2 ^ is_lenbits s) by (subst i; apply BITSv_bound; lia).
    assert (TL1 : exists ext, tab_ok LENS (cat (is_codes s1) (is_lencode s1)) (is_lenbits s1) ext = true
                              /\ ext <= cext (is_lencode s1)) by exact TLx.
    pose proof (code_op_range here) as Hopr. rewrite Eh in Hop, Hopr.
    pose proof (link_op_of s1 i TL1 Hi2 Hop) as Hop1.
    pose proof (link_facts s1 i TL1 Hi2 Hop1) as (Lb & Lbo & LSUB). cbv zeta in Lb, Lbo, LSUB.
    change (is_lencode s1) with (is_lencode s) in Lb, Lbo, LSUB |- *. change (is_lenbits s1) with (is_lenbits s) in Lb.
    subst here.
    assert (H9 : getr Rb 9 = zw FA) by (rewrite LF by reflexivity; exact F9).
    assert (H21 : getr Rb 21 = zw SHB) by (rewrite LF by reflexivity; exact F21).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    set (lc := code_at s1 (is_lencode s) i) in *.
    pose proof (code_bits_range lc) as Rlc.
    assert (E2 : DECODE2 (is_lencode s) lc (mkW s1 c r1)
                 = if wrap32 (code_bits lc + code_bits (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))))
                        <=? ir_bits r1
                   then ARun (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))) (mkW s1 c r1)
                   else (PULLBYTE ;; DECODE_k 7 (is_lencode s) (ls_idx2 lc)
                                      (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s1 c r1))
      by (unfold DECODE2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.DECODE_k_S).
    pose proof (LSUB (ir_hold r1) ltac:(lia)) as (Hb2 & Hix & TM2).
    pose proof (code_bits_range (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1)))) as Rb2.
    rewrite wrap32_id in E2 by lia.
    rewrite E2.
    assert (Hn2 : 2 ^ is_lenbits s <= cext (is_lencode s)) by lia.
    assert (W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None)
      by (intros x Hx; apply WW; left; lia).
    assert (Rput : 0 <= ir_put r0 <= NO) by lia.
                                                
    pose proof (KNEXT (mkW s1 c r0) r1 Mb C HM S5a S5d S5e S5b Rput) as HMk.
    cbn [wset_r w_s w_c w_r] in HMk.
    set (mk := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
    assert (C320k : cell s6a_segs mk (FA + 320) 8 SHK) by (subst mk; cwo C320).
    assert (C512k : cell s6a_segs mk (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst mk; cwo C512).
    assert (HQk : Q mk) by (subst mk; apply QW; exact HQ).
    pose proof (@ialink fx Mb Rb FA (ctab6a v (is_lencode s)) (cext (is_lencode s)) i (ir_hold r1) (ir_bits r1)
                  (I0 + ir_next r1) (ir_have r1) (code_at s1 (is_lencode s)) RNG) as LK.
    fold lc in LK. feed LK sd.
    assert (GFk : forall R1, (forall q, reg_in q [10; 12; 13; 14; 19; 20; 22; 25; 26; 31]%bv = false ->
                                         getr R1 q = getr Rb q) ->
                  forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30;
                                      31]%bv = false -> getr R1 q = getr R0 q).
    { intros R1 Qf q Hq. rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply LF. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    destruct (Z.leb_spec (code_bits lc + code_bits (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))))
                         (ir_bits r1)) as [Hhit|Hmiss].
    -                                           
      assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1)
                   = ARun (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1))) (mkW s1 c r1))
        by (rewrite E2; destruct (Z.leb_spec (code_bits lc + code_bits (code_at s1 (is_lencode s)
              (ls_idx2 lc (ir_hold r1)))) (ir_bits r1)); [reflexivity | lia]).
      exists r1, mk. split; [reflexivity|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1_link s1 lc c r1 _ r1 Hop ED)|].
      split; [exact HQk|].
      specialize (LK true Hhit). cbv iota in LK.
      destruct LK as (R1 & Ms1 & Q12 & Q26 & Q20 & Q19 & Q22 & Q25 & Q14 & Qf).
      unfold ialk_mem in Ms1. fold mk in Ms1.
      split.
      + assert (G30 : getr R1 30 = zw (code_bits lc)) by (rewrite Qf by reflexivity; exact L30).
        assert (G29 : getr R1 29 = zw (InflA_Di1a.here_w lc / 2 ^ 8)) by (rewrite Qf by reflexivity; exact L29).
        assert (G15 : getr R1 15 = zw (ir_bits r1)) by (rewrite Qf by reflexivity; exact L15).
        assert (G22 : getr R1 22 = zw (code_bits lc + 64 + -64)) by (rewrite Q22; f_equal; lia).
        assert (G23 : getr R1 23 = zw (ir_hold r1)) by (rewrite Qf by reflexivity; exact L23).
        pose proof (GFk R1 Qf) as GF1.
        pose proof (len2A_end s c r1 R0 R1 mk lc (code_at s1 (is_lencode s) (ls_idx2 lc (ir_hold r1)))
                      (code_bits lc + 64) (ir_bits r1)) as LE.
        feed LE sd.
        destruct LE as (R2 & Ms2 & L2 & HM2).
        exists R2. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|]. split; [exact L2 | exact HM2].
      + split; [exact RI1|]. split; [exact S5|]. split; [exact TM2 | split; [exact Hhit | exact N41]].
    -                      
      specialize (LK false Hmiss). cbv iota in LK.
      destruct LK as (R1 & Ms1 & Q12 & Q26 & Q20 & Q19 & Q22 & Q25 & Q14 & Qf).
      unfold ialk_mem in Ms1. fold mk in Ms1.
      assert (HNI0 : 0 < NI) by lia.
      pose proof (fa_in v RNG FP) as RIn.
      assert (RIsh : 0 < NI -> rng RNG (shadow_of I0) (Z.of_nat (nshz I0 NI)))
        by (intros H4; apply (fa_sh v RNG FP); right; left; split; [reflexivity | exact H4]).
                                                                                             
      set (MI := fun (r : iregs) (Mm : word -> option byte) =>
                   same5 r0 r /\ LMEMA v (mkW s1 c r) Mm /\ cell s6a_segs Mm (FA + 320) 8 SHK
                   /\ cell s6a_segs Mm (FA + 512) 8 (Z.shiftr (S + 108) 3) /\ Q Mm).
      assert (HMI0 : MI r1 mk).
      { unfold MI. split; [exact S5|]. split; [exact HMk|]. split; [exact C320k|]. split; [exact C512k | exact HQk]. }
      assert (MIF : forall r Mm, MI r Mm ->
                mi2_facts FA ZP (ctab6a v (is_lencode s)) (cext (is_lencode s)) I0 NI (ir_ret r0 mod 2 ^ 64) s1
                  (is_lencode s) c r Mm).
      { intros r Mm (T5 & HMm & _). destruct T5 as (T5a & T5b & T5c & T5d & T5e). unfold mi2_facts.
        pose proof (ia_open v RNG _ Mm C FP HMm) as OPm.
        destruct OPm as [_ _ _ _ _ _ _ _ _ _ ZZm FSm WWm _ _ _ _ _].
        pose proof (ctab6a_cells v (mkW s1 c r) Mm (is_lencode s) HMm Hlofs) as TABm. cbn [w_s] in TABm.
        pose proof (ia_tab_sh v C RNG (mkW s1 c r) Mm (is_lencode s) FP HMm Hlofs Hn0)
          as (_ & _ & _ & ZAm & _ & _ & _ & _).
        pose proof (la_in _ _ _ HMm) as INm. cbn [w_c] in INm.
        pose proof (la_sh _ _ _ HMm) as (_ & _ & ZIm & _).
        split; [intros j Hj; rewrite code_at_cat; exact (TABm j Hj)|]. split; [exact ZAm|].
        split; [exact INm|]. split; [exact (ZIm HNI0)|].
        split; [exact (la_nextc _ _ _ HMm)|].
        split; [intros x Hx; apply WWm; left; lia|]. split; [exact ZZm|].
        split; [rewrite <- T5e; exact (cell8_mod _ _ _ (la_retc _ _ _ HMm)) | fsl FSm]. }
      assert (MIS : forall r Mm, MI r Mm -> RINV NI NO r -> 0 < ir_have r ->
                MI (pull1 c r) (wbytes Mm (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r + 1)))).
      { intros r Mm (T5 & HMm & M320 & M512 & MQ) RIr Hhr. pose proof RIr as (r1' & r2' & r3' & r4' & r5' & r6' & _).
        pose proof T5 as (T5a & T5b & T5c & T5d & T5e).
        unfold MI.
        split; [exact (same5_trans _ _ _ T5 ltac:(repeat split; reflexivity))|].
        split.
        { pose proof (KNEXT (mkW s1 c r) (pull1 c r) Mm C HMm eq_refl eq_refl eq_refl eq_refl
                        ltac:(cbn [w_r]; lia)) as K.
          cbn [wset_r w_s w_c w_r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_next] in K.
          replace (I0 + ir_next r + 1) with (I0 + (ir_next r + 1)) by lia. exact K. }
        split; [cwo M320|]. split; [cwo M512 | apply QW; exact MQ]. }
      assert (K30 : getr R1 30 = zw (code_bits lc)) by (rewrite Qf by reflexivity; exact L30).
      assert (K16 : getr R1 16 = zw (ctab6a v (is_lencode s))) by (rewrite Qf by reflexivity; exact L16).
      assert (K17 : getr R1 17 = zw 1) by (rewrite Qf by reflexivity; exact L17).
      assert (K9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact H9).
      assert (K21 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact H21).
      assert (K28 : getr R1 28 = zw (I0 + ir_next r1)) by (rewrite Qf by reflexivity; exact L28).
      assert (K6 : getr R1 6 = zw (ir_have r1)) by (rewrite Qf by reflexivity; exact L6).
      assert (K7 : getr R1 7 = zw (8 * ir_have r1)) by (rewrite Qf by reflexivity; exact L7).
      assert (K5 : getr R1 5 = zw (ir_bits r1)) by (rewrite Qf by reflexivity; exact L5).
      assert (HNEED2 : forall h, 0 <= h -> code_bits (code_at s1 (is_lencode s) (ls_idx2 lc h)) <= 15)
        by (intros h Hh; destruct (LSUB h Hh) as (Q' & _ & _); apply (Z.le_trans _ _ _ Q'); lia).
      assert (HIX2 : forall h, 0 <= h -> ls_idx2 lc h < cext (is_lencode s))
        by (intros h Hh; exact (proj1 (proj2 (LSUB h Hh)))).
      assert (HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47) by lia.
      assert (Hnx1 : 0 <= I0 + ir_next r1 /\ I0 + ir_next r1 + ir_have r1 < 2 ^ 63) by lia.
      assert (HZ : 0 < ZP < 2 ^ 47) by lia.
      pose proof (@ia_len2_loop fx RNG R1 FA ZP (ctab6a v (is_lencode s)) (cext (is_lencode s)) i I0 NI NO
                    (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_ret r0 mod 2 ^ 64) s1 (is_lencode s) c MI) as LP.
      fold lc in LP. feed LP sd.
      specialize (LP 7%nat r1 R1 mk).
      lazymatch type of LP with ?A -> _ => assert (IJS0 : A) end.
      { unfold IJS2, ia2_frame. split; [reflexivity|]. split; [exact Q14|].
        split; [rewrite Qf by reflexivity; exact L11|]. split; [exact Q25|].
        split; [rewrite Qf by reflexivity; exact L23|]. split; [rewrite Q22; f_equal; unfold lc; lia|].
        split; [intros q _; reflexivity | exact HMI0]. }
      specialize (LP IJS0 RI1
                    ltac:(cbv beta; rewrite wrap32_id by lia; exact Hmiss)
                    ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)).
      destruct ((PULLBYTE ;; DECODE_k 7 (is_lencode s) (ls_idx2 lc)
                   (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s1 c r1))
        as [here2 w2 | w2 | rc w2] eqn:EP; [| | exact LP].
      + destruct LP as (r2 & R2 & M2 & -> & Ms2 & HJE & RI2 & S52 & T52 & Eh2 & Hb22).
        destruct HJE as (N42 & E14 & E11 & E25 & E23 & E22 & E12 & E26 & EF & (ES5 & EHM & E320 & E512 & EQ)).
        unfold ia2_frame in EF.
        assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1) = ARun here2 (mkW s1 c r2))
          by (rewrite E2; destruct (Z.leb_spec (code_bits lc + code_bits (code_at s1 (is_lencode s)
                (ls_idx2 lc (ir_hold r1)))) (ir_bits r1)); [lia | first [reflexivity | exact EP]]).
        exists r2, M2. split; [reflexivity|].
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1_link s1 lc c r1 _ r2 Hop ED)|].
        split; [exact EQ|].
        pose proof RI2 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
        pose proof (LSUB (ir_hold r2) ltac:(lia)) as (Hb2' & Hix' & TM2').
        rewrite <- Eh2 in Hb2', TM2'.
        cbv beta in Hb22. fold lc in Hb22.
        rewrite wrap32_id in Hb22 by (pose proof (code_bits_range here2); unfold lc in *; lia).
        fold lc in Hb22.
        split.
        * assert (G30 : getr R2 30 = zw (code_bits lc)) by (rewrite EF by reflexivity; exact K30).
          assert (G29 : getr R2 29 = zw (InflA_Di1a.here_w lc / 2 ^ 8))
            by (rewrite EF by reflexivity; rewrite Qf by reflexivity; exact L29).
          assert (G12 : getr R2 12 = zw (InflA_Di1a.here_w here2)) by (rewrite Eh2; exact E12).
          assert (G26 : getr R2 26 = zw (InflA_Di1a.here_w here2 / 2 ^ 8)) by (rewrite Eh2; exact E26).
          assert (G15 : getr R2 15 = zw (ir_bits r1))
            by (rewrite EF by reflexivity; rewrite Qf by reflexivity; exact L15).
          assert (G22 : getr R2 22 = zw (code_bits lc + ir_bits r1 - ir_bits r2 + 64 + -64))
            by (rewrite E22; f_equal; unfold lc; lia).
          assert (GF2 : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29;
                                           30; 31]%bv = false -> getr R2 q = getr R0 q).
          { intros q Hq. rewrite EF by (eapply reg_in_sub; [| exact Hq]; reflexivity). exact (GFk R1 Qf q Hq). }
          pose proof (len2A_end s c r2 R0 R2 M2 lc here2 (code_bits lc + ir_bits r1 - ir_bits r2 + 64) (ir_bits r1))
            as LE.
          feed LE sd.
          destruct LE as (R3 & Ms3 & L3 & HM3).
          exists R3. split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
          split; [exact L3 | exact HM3].
        * split; [exact RI2|]. split; [exact ES5|]. split; [exact TM2' | split; [lia | lia]].
      + destruct LP as (r2 & R2 & M2 & -> & Ms2 & HJD & RI2 & S52 & T52 & Hz & Hb22).
        destruct HJD as (D5 & D17 & D26 & D23 & DF & (Md & (DS5 & DHM & D320 & D512 & DQ) & ->)).
        assert (ED : DECODE2 (is_lencode s) lc (mkW s1 c r1) = ALeave (mkW s1 c r2))
          by (rewrite E2; destruct (Z.leb_spec (code_bits lc + code_bits (code_at s1 (is_lencode s)
                (ls_idx2 lc (ir_hold r1)))) (ir_bits r1)); [lia | first [reflexivity | exact EP]]).
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_after1_leave2 s1 lc c r1 _ Hop ED)|].
        pose proof RI2 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
        destruct DS5 as (T5a & T5b & T5c & T5d & T5e).
        exists R2, (ia2_dry_mem Md FA (I0 + ir_next r1) (ir_have r1)).
        split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        assert (EN : I0 + ir_next r1 + ir_have r1 = I0 + ir_next r2) by lia.
        split; [|split; [cbn [w_r]; exact T5a | unfold ia2_dry_mem; apply QW; exact DQ]].
        pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        unfold loop_postA, InflCallC.lfix. split; [|split; [|split]].
        * pose proof (KNEXT (mkW s1 c r2) r2 Md C DHM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as HML.
          cbn [wset_r w_s w_c w_r] in HML |- *.
          exists (ir_ret r2). unfold ia2_dry_mem. rewrite EN. destruct r2; exact HML.
        * apply LXA_U.
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r0 s1 c r2 HX'); subst s1; cbn [is_mode is_wrap is_wbits is_flags
                   is_havedict is_back iset_back]; try reflexivity; rewrite ?Hmode.
          all: first [ exact T5c | rewrite T5e; exact HXr | exact HXm
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, LEN, SYNC; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ].
        * subst s1. split; [reflexivity | split; reflexivity].
        * cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA]; cbn [w_r].
          assert (KP : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29;
                                           30; 31]%bv = false -> getr R2 q = getr R0 q).
          { intros q Hq. rewrite DF by (eapply reg_in_sub; [| exact Hq]; reflexivity). exact (GFk R1 Qf q Hq). }
          split; [|split].
          -- split; [rewrite KP by reflexivity; exact F2|]. split; [rewrite KP by reflexivity; exact F8|].
             split; [rewrite KP by reflexivity; exact F9|]. split; [rewrite KP by reflexivity; exact F18|].
             split; [rewrite KP by reflexivity; exact F21|]. split; [rewrite KP by reflexivity; exact F27|].
             split; [rewrite KP by reflexivity; exact F24|]. split; [rewrite KP by reflexivity; exact F3|].
             split; [rewrite KP by reflexivity; exact F4 | rewrite KP by reflexivity; exact F1].
          -- split; [rewrite D17, Hz; reflexivity|]. split; [exact D23 | exact D5].
          -- rewrite D26, T5e. apply zw_eqm. rewrite Zmod_mod. reflexivity.
  Qed.
End L2.
End FXG.
