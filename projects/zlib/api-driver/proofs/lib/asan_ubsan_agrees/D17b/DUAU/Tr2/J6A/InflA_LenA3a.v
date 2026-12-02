                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                  
                                                                                                                   
                                                                                                                   
                                                                                                                
                            
                                                                                                        
                                                                       
                                                                                                            
                                                                  
                                                                                                        
                                                                                                 
                                                                                                               
                                                                                                              
                                                                                                         
                                                                                                              
                                                                                                      
                                                                                                            
                                                                   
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Len3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenA2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lx1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

                                                                                                            
                             
Local Ltac feed W tac :=
  repeat (let T := type of W in
          lazymatch T with
          | ?A -> ?B =>
              let HA := fresh "HA" in
              assert (HA : A) by (first [tac | idtac "FEED-LEFT" A; fail 1]);
              specialize (W HA); clear HA
          end).
Local Ltac sd :=
  first [ eassumption | lia | apply Z.mod_pos_bound; lia ].
                                            
Local Ltac cwo Cx :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [exact Cx | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia].

                                                                               
Lemma arm_postA_back : forall v w0 w1 M0 M1 res R' M' pc',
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

Section L3.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation SHK := ((S + 7164) / 2 ^ 3 + 2147450880).

  Hypothesis KMODE : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 x)).
  Hypothesis KBACK : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 x)).
  Hypothesis KEXTRA : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_extra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 116)) (Z_to_le_bytes 4 x)).
  Hypothesis KMSG : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (m p : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_ok m p ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_c w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w) m)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48)) (Z_to_le_bytes 8 p)).
  Hypothesis LNZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenXa.lenext_nzA.
  Hypothesis LZT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenXa.lenext_ztailA.

  Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

  Lemma len3A : forall s c r0 r2 R0 Rb M0 Mb here BK mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r0 r2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.LFIXA7 v R0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 (BK + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here)) c r2) Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r0) M0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenA2a.L2REG v r2 here R0 Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS mb here = true -> mb <= 15 -> 0 <= BK <= 15 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r2 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS4a.ials_E) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r0) M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_res here BK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r2) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r0) M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_res here BK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r2) M'.
  Proof using C FP KMODE KBACK KEXTRA KMSG LNZ LZT.
    intros s c r0 r2 R0 Rb M0 Mb here BK mb Hmode HD RI2 RI0 S5 HX HF HM C512 MF0 HL Hb TM Hmb HBK N4.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & TLx & Hlofs & TDx & Hdofs).
    pose proof RI2 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11).
    pose proof RI0 as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
    pose proof S5 as (S5a & S5b & S5c & S5d & S5e).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG _ Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    unfold LFIXA7 in HF. destruct HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    destruct HL as (L13 & L14 & L17 & L23 & L5 & L12 & L6 & LF).
    assert (C504 : cell s6a_segs Mb (FA + 504) 8 (shadow_of (S + 8))) by fsl FS.
    assert (C488 : cell s6a_segs Mb (FA + 488) 8 BAD) by fsl FS.
    assert (C480 : cell s6a_segs Mb (FA + 480) 8 (S + 8)) by fsl FS.
    assert (C216 : cell s6a_segs Mb (FA + 216) 8 (S + 7164)) by fsl FS.
    assert (C224 : cell s6a_segs Mb (FA + 224) 8 (ZP + 48)) by fsl FS.
    assert (C168 : cell s6a_segs Mb (FA + 168) 8 (S + 116)) by fsl FS.
    assert (C408 : cell s6a_segs Mb (FA + 408) 8 (ca_FK v)) by fsl FS.
    assert (Hfk : 0 <= ca_FK v < 2 ^ 64) by (pose proof (ia_FK v C); lia).
    assert (H21 : getr Rb 21 = zw SHB) by (rewrite LF by reflexivity; exact F21).
    assert (H9 : getr Rb 9 = zw FA) by (rewrite LF by reflexivity; exact F9).
    assert (W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> Mb x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> Mb x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (W48 : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> Mb x <> None)
      by (intros x Hx; apply WW; right; right; lia).
    assert (HZ : 0 < ZP < 2 ^ 47) by lia.
    pose proof (code_op_range here) as Hopr. pose proof (code_bits_range here) as Hbr.
    pose proof (code_val_range here) as Hvr.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_res. cbv zeta.
    set (r' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (code_bits here)) in *.
    set (s2 := iset_length (iset_back (iset_back s 0) (swrap32 (BK + code_bits here))) (code_val here)) in *.
    assert (Er' : ir_put r' = ir_put r0 /\ ir_out r' = ir_out r0 /\ ir_ret r' = ir_ret r0 /\ ir_next r' = ir_next r2
                  /\ ir_have r' = ir_have r2 /\ ir_left r' = ir_left r0 /\ ir_in r' = ir_in r0
                  /\ ir_hold r' = Z.shiftr (ir_hold r2) (code_bits here) /\ ir_bits r' = ir_bits r2 - code_bits here).
    { subst r'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop. cbn [ir_put ir_out ir_ret ir_next ir_have ir_left ir_in ir_hold ir_bits
                                              irset_bits irset_hold].
      rewrite wrap32_id by lia. repeat split; first [assumption | lia]. }
    destruct Er' as (Ep & Eo & Er & En & Eh & El & Ei & Ehd & Ebt).
                                                                               
    assert (HMr : LMEMA v (mkW s2 c r') Mb).
    { exact (InflMemS6a.lmemA_rset v (mkW s2 c r2) r' Mb HM En ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)
               ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)). }
    assert (Rput : 0 <= ir_put r' <= NO) by lia.
    assert (SB : same_blocksA s s2) by (subst s2; split; [reflexivity | split; reflexivity]).
    assert (HFx : forall R1, getr R1 15 = zw (S + 8) ->
                    (forall q, reg_in q [1; 10; 11; 12; 13; 15; 17]%bv = false -> getr R1 q = getr Rb q) ->
                    getr R1 1 = zw (ca_FK v) -> LFIXA v R1).
    { intros R1 P15 Pf P1. unfold LFIXA. repeat split.
      all: first [ exact P15 | exact P1 | rewrite Pf by reflexivity; rewrite LF by reflexivity; assumption ]. }
    destruct (term_ok_LENS _ _ TM) as (Bh & [(O0 & V0) | [(O16 & V3 & VX & O21) | (O64 & O16')]]).
    -          
      replace (code_op here =? 0) with true by (symmetry; apply Z.eqb_eq; exact O0).
      pose proof (@iaex_lit fx Mb Rb FA S ZP (code_op here) (ir_have r2) (ca_FK v) RNG) as XL. feed XL sd.
      destruct XL as (R1 & Ms1 & P15 & Pf).
      unfold iaex_lit_mem in Ms1. replace (BAD + -4) with LIT in Ms1 by (unfold LIT, BAD; reflexivity).
      pose proof (KMODE (mkW s2 c r') Mb LIT C HMr ltac:(cbn [w_r]; lia)) as K2. cbn [wset_s w_s w_c w_r] in K2.
      assert (HX1 : LXA v (mkW (iset_mode s2 LIT) c r')).
      { pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s2;
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode];
          try reflexivity; rewrite ?Hmode.
        all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                   | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, LIT, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, LIT, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { apply HFx; [exact P15 | intros q Hq; apply Pf; eapply reg_in_sub; [| exact Hq]; reflexivity |].
        rewrite Pf by reflexivity. rewrite LF by reflexivity. exact F1. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s2 LIT) c r') R1 _ FP K2 HX1 HF1
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Eh; exact L17)
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L23)
                  ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L5)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, LIT, MEM; lia)
                  ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
      exists R2, M2, (pca_arm LIT). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      cbn [w_r] in MF2. rewrite Ep in MF2.
      assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
      { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2]. mfw. }
      split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
      cbn [arm_postA w_s w_r is_mode iset_mode].
      split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
      rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
    -                            
      destruct (op_base_tests _ O16) as (L16 & L64 & L32 & L240 & L15 & N0).
      replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
      assert (E32 : (Z.land (code_op here) 32 =? 0) = true) by (apply Z.eqb_eq; exact L32).
      assert (E64 : (Z.land (code_op here) 64 =? 0) = true) by (apply Z.eqb_eq; exact L64).
      rewrite E32, E64. cbn [negb].
      pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
      cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
      pose proof (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r2 (code_bits here) RI2 ltac:(lia)) as (EW & RIx).
      assert (RI' : RINV NI NO r') by (subst r'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop; rewrite EW; exact RIx).
      set (x := Z.land (code_op here) 15) in *.
      assert (EX4 : code_op here mod 2 ^ 4 = x)
        by (subst x; rewrite <- Z.land_ones by lia; reflexivity).
      pose proof (KEXTRA (mkW s2 c r') Mb x C HMr ltac:(cbn [w_r]; lia)) as K1. cbn [wset_s w_s w_c w_r] in K1.
      pose proof (KMODE (mkW (iset_extra s2 x) c r') _ LENEXT C K1 ltac:(cbn [w_r]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      set (s3 := iset_mode (iset_extra s2 x) LENEXT) in *.
      set (M3 := wbytes (wbytes Mb (zw (S + 116)) (Z_to_le_bytes 4 x)) (zw (S + 8)) (Z_to_le_bytes 4 LENEXT)) in *.
      assert (HX3 : LXA v (mkW s3 c r')).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s3 s2;
          cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode iset_extra];
          try reflexivity; rewrite ?Hmode.
        all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                   | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, LENEXT, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok; split; [intros _; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv by lia; lia
                                                    | unfold LENEXT, DIST; intros Hc; discriminate Hc] ]. }
      assert (HLF : lenext_factsA NI NO (ca_WN v) s3 c).
      { assert (EX : x = code_op here - 16) by (subst x; exact L15).
        assert (P1 : 1 <= Z.shiftl 1 x) by (rewrite Z.shiftl_1_l; pose proof (Z.pow_pos_nonneg 2 x ltac:(lia) ltac:(lia)); lia). rewrite EX in P1.
        unfold lenext_factsA, dist_factsA; subst s3 s2;
          cbn [is_length is_extra is_sane is_back is_whave is_wsize is_wnext is_window is_codes is_distcode
               is_distbits iset_mode iset_extra iset_length iset_back].
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv by lia.
        split; [lia|]. split; [lia|]. split; [rewrite EX; exact VX|].
        split; [exact Hsane|]. split; [lia|]. split; [lia|].
        split; [exact Hwh|]. split; [exact Hwn|]. split; [exact Hwl|]. split; [exact Hws|]. split; [exact Hwb|].
        split; [exact CI|]. split; [exact TDx | exact Hdofs]. }
      assert (HV1 : forall R1, getr R1 17 = zw (ir_have r2) ->
                      (forall q, reg_in q [1; 10; 11; 12; 13; 15; 17]%bv = false -> getr R1 q = getr Rb q) ->
                      LVARSA v (mkW s3 c r') R1).
      { intros R1 P17 Pf. cbv beta iota zeta delta [LVARSA]; cbn [w_r].
        split; [rewrite Eh; exact P17|].
        split; [rewrite Pf by reflexivity; rewrite Ehd; exact L23|].
        rewrite Pf by reflexivity. rewrite Ebt. exact L5. }
      assert (C512' : cell s6a_segs M3 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { subst M3. apply cell_write_other; [| lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                          | rewrite length_Z_to_le_bytes; clear - DSF FA0 FA1 S0 S1; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
          [exact C512 | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; clear - DSF FA0 FA1 S0 S1; lia]. }
      assert (MF3 : MFRAMEAN v (ir_put (w_r (mkW s c r0))) (ir_put (w_r (mkW s3 c r'))) M0 M3).
      { cbn [w_r]. rewrite Ep. eapply MFRAMEAN_trans; [exact MF0|]. subst M3.
        apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes Mb (zw (S + 116)) (Z_to_le_bytes 4 x))); mfw. }
      assert (SB3 : same_blocksA (w_s (mkW s c r0)) (w_s (mkW s3 c r')))
        by (cbn [w_s]; subst s3 s2; split; [reflexivity | split; reflexivity]).
      assert (Hx15 : 0 <= x <= 15) by lia.
      assert (N4' : 0 <= ir_next r') by (rewrite En; exact N4).
      destruct (Z.eq_dec x 0) as [Z15|N15].
      + assert (Z4m : code_op here mod 2 ^ 4 = 0) by (rewrite EX4; exact Z15).
        pose proof (@iaex_lenext0 fx Mb Rb FA S ZP (code_op here) (ir_have r2) (ca_FK v) RNG) as XL. feed XL sd.
        destruct XL as (R1 & Ms1 & P13 & P15 & P1 & P17 & Pf).
        unfold iaex_lenext_mem in Ms1. replace (BAD + -8) with LENEXT in Ms1 by (unfold LENEXT, BAD; reflexivity).
        rewrite EX4 in Ms1. fold M3 in Ms1.
        destruct (LZT v RNG s3 c r' R1 M3 C FP ltac:(reflexivity) HLF RI' ltac:(exact Z15)
                    ltac:(unfold LXREGA, ENTRYA_L; split; [exact K2|]; split; [exact HX3|];
                          split; [exact (HFx R1 P15 Pf P1)|]; split; [exact (HV1 R1 P17 Pf) | exact C512'])
                    N4')
          as (R' & M' & pc' & Ms2 & HP & HFN).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split; [exact (arm_postA_back v (mkW s c r0) (mkW s3 c r') M0 M3 _ R' M' pc' HP SB3 (MFRAMEAN_of v _ _ _ _ MF3))
               | exact (res_frameN_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ M' HFN MF3)].
      + assert (N4m : code_op here mod 2 ^ 4 <> 0) by (rewrite EX4; exact N15).
        pose proof (@iaex_lenext fx Mb Rb FA S ZP (code_op here) (ir_have r2) (ca_FK v) RNG) as XL. feed XL sd.
        destruct XL as (R1 & Ms1 & P13 & P15 & P1 & P17 & Pf).
        unfold iaex_lenext_mem in Ms1. replace (BAD + -8) with LENEXT in Ms1 by (unfold LENEXT, BAD; reflexivity).
        rewrite EX4 in Ms1, P13. fold M3 in Ms1.
        destruct (LNZ v RNG s3 c r' R1 M3 C FP ltac:(reflexivity) HLF RI' ltac:(exact N15)
                    ltac:(unfold LXREGA, ENTRYA_L; split; [exact K2|]; split; [exact HX3|];
                          split; [exact (HFx R1 P15 Pf P1)|]; split; [exact (HV1 R1 P17 Pf) | exact C512'])
                    P13 N4')
          as (R' & M' & pc' & Ms2 & HP & HFN).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        split; [exact (arm_postA_back v (mkW s c r0) (mkW s3 c r') M0 M3 _ R' M' pc' HP SB3 (MFRAMEAN_of v _ _ _ _ MF3))
               | exact (res_frameN_chain v (mkW s c r0) (mkW s3 c r') M0 M3 _ M' HFN MF3)].
    -                                     
      assert (N0 : code_op here <> 0) by (intros E; rewrite E in O64; exact (O64 eq_refl)).
      replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
      pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
      cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
      destruct (Z.eqb_spec (Z.land (code_op here) 32) 0) as [Z32|N32]; cbn [negb].
      +          
        replace (negb (Z.land (code_op here) 64 =? 0)) with true
          by (symmetry; apply negb_true_iff, Z.eqb_neq; exact O64).
        pose proof (@iaex_bad fx Mb Rb FA S ZP (code_op here) (ir_have r2) (ca_FK v) RNG) as XL. feed XL sd.
        destruct XL as (R1 & Ms1 & P15 & P1 & P17 & Pf).
        unfold iaex_bad_mem in Ms1.
        pose proof (KMSG (mkW s2 c r') Mb MSG_invalid_literal_length_code IA_MSG_LL C HMr ltac:(cbn [w_r]; lia)
                      ltac:(right; vm_compute; left; reflexivity)) as K2.
        cbn [wset_c w_s w_c w_r] in K2.
        pose proof (KMODE (mkW s2 (icset_msg c MSG_invalid_literal_length_code) r') _ BAD C K2
                      ltac:(cbn [w_r]; lia)) as K3.
        cbn [wset_s w_s w_c w_r] in K3.
        assert (HX1 : LXA v (mkW (iset_mode s2 BAD) (icset_msg c MSG_invalid_literal_length_code) r')).
        { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r0 _ _ r' HX'); subst s2;
            cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode ic_msg icset_msg];
            try reflexivity; rewrite ?Hmode.
          all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr
                     | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_literal_length_code; lia end
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, BAD, SYNC; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
        assert (HF1 : LFIXA v R1).
        { apply HFx; [exact P15 | intros q Hq; apply Pf; eapply reg_in_sub; [| exact Hq]; reflexivity | exact P1]. }
        destruct (ia_head_entryN v C RNG (mkW (iset_mode s2 BAD) (icset_msg c MSG_invalid_literal_length_code) r') R1 _
                    FP K3 HX1 HF1
                    ltac:(cbn [w_r]; rewrite Eh; exact P17)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L23)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L5)
                    ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                    ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
        exists R2, M2, (pca_arm BAD). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        cbn [w_r] in MF2. rewrite Ep in MF2.
        assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
        { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes Mb (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_LL))); mfw. }
        split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
        cbn [arm_postA w_s w_r is_mode iset_mode].
        split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
        rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
      +           
        pose proof (@iaex_type fx Mb Rb FA S ZP (code_op here) (ir_have r2) (ca_FK v) RNG) as XL. feed XL sd.
        destruct XL as (R1 & Ms1 & P15 & Pf).
        unfold iaex_type_mem in Ms1. replace (BAD + -18) with TYPE in Ms1 by (unfold TYPE, BAD; reflexivity).
        pose proof (KBACK (mkW s2 c r') Mb (-1) C HMr ltac:(cbn [w_r]; lia)) as K2. cbn [wset_s w_s w_c w_r] in K2.
        pose proof (KMODE (mkW (iset_back s2 (-1)) c r') _ TYPE C K2 ltac:(cbn [w_r]; lia)) as K3.
        cbn [wset_s w_s w_c w_r] in K3.
        assert (HX1 : LXA v (mkW (iset_mode (iset_back s2 (-1)) TYPE) c r')).
        { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r0 _ c r' HX'); subst s2;
            cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_back iset_length iset_mode];
            try reflexivity; rewrite ?Hmode.
          all: first [ rewrite Ei; reflexivity | rewrite Er; exact HXr | exact HXm
                     | unfold LEN, HEAD; discriminate | unfold LEN, BAD; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, TYPE, SYNC; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, TYPE, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
        assert (HF1 : LFIXA v R1).
        { apply HFx; [exact P15 | intros q Hq; apply Pf; eapply reg_in_sub; [| exact Hq]; reflexivity |].
          rewrite Pf by reflexivity. rewrite LF by reflexivity. exact F1. }
        destruct (ia_head_entryN v C RNG (mkW (iset_mode (iset_back s2 (-1)) TYPE) c r') R1 _ FP K3 HX1 HF1
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Eh; exact L17)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ehd; exact L23)
                    ltac:(cbn [w_r]; rewrite Pf by reflexivity; rewrite Ebt; exact L5)
                    ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, TYPE, MEM; lia)
                    ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia)) as (R2 & M2 & Ms2 & HE & MF2).
        exists R2, M2, (pca_arm TYPE). split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
        cbn [w_r] in MF2. rewrite Ep in MF2.
        assert (MFN : MFRAMEAN v (ir_put r0) (ir_put r0) M0 M2).
        { eapply MFRAMEAN_trans; [exact MF0|]. eapply MFRAMEAN_trans; [| exact MF2].
          apply (MFRAMEAN_trans v _ (ir_put r0) _ _ (wbytes Mb (zw (S + 7164)) (Z_to_le_bytes 4 (-1)))); mfw. }
        split; [| cbn [res_frameN w_r]; rewrite Ep; exact MFN].
        cbn [arm_postA w_s w_r is_mode iset_mode].
        split; [reflexivity|]. split; [exact HE|]. split; [subst s2; split; [reflexivity | split; reflexivity]|].
        rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MFN).
  Qed.
End L3.
End FXG.
