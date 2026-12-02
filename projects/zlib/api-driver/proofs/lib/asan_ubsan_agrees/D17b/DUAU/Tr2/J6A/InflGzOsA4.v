(* AU inflate library text. *)                                                                                                  
                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                                 
                                                                                                                     
                   
                                                                                                       
                                                                                                                      
                                                                                                                    
                                                                                                                       
                           
                                                                                                                      
                                 
                                                                                                                  
                                                                                                                 
                                              
                                                                                                                    
                            
                                                                                                                       
(*                    driver world, the N-forms back: 1 `proj1 NPw` (the driver's NPA is the bound itself); 0 theorem(s) renamed _N with the lead's statements given back: - *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (1) *)
                                                                                                                                                                                                   
(* ASan inflate(), H2 (              ,           ): OS without a record, over EXTRA's core:
   - os_modeX: mode := EXLEN, into EXLEN's code (InflGzExlA9.exl_fromN / exl_fromP);
   - os_tailG: after NEEDBITS(16), head = NULL (ios_t0), the header crc off (ios_hc_off / ios_hc_w0) or on
     (ios_hc_on, crc32(check, hbuf, 2) by InflGzExlA6.gz_crc_callA2, ios_hc_ret), then os_modeX;
   - the model steps are U's InflGzOsM.arm_OS_run / _leave; the state handed to EXLEN keeps pinvc (InflGzOsA3). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExlM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzOsM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzOsA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Local Ltac ar_prune :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with
      | Prop => lazymatch T with
                | context [ Z.le _ _ ] => fail
                | context [ Z.lt _ _ ] => fail
                | context [ @eq Z _ _ ] => fail
                | _ => clear H
                end
      end
  end.
Local Ltac lia_ar := first [ solve [ ar_prune; lia ] | lia ].
Local Ltac ia_feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | iaA_arith | (iaA_keepr; iaA_arith)
                                       | eassumption | (iaA_keepr; eassumption)];
               specialize (W H); clear H
  end.

Lemma disp_OS : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_OS w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ios_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_A.
Proof. reflexivity. Qed.

Section P12.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Hypothesis XC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA5.arm_EXTRA_coreAT.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  (** LXA across OS's fields into EXLEN *)
  Lemma LXA_osX : forall s c r s' r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r (iset_mode s' EXLEN) c r' HX); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                               is_back w_s w_c w_r];
      try rewrite Hm; try assumption.
    - unfold OS, HEAD. discriminate.
    - unfold OS, BAD. discriminate.
    - unfold live_modeA, EXLEN, SYNC. lia.
    - unfold bk_okA, EXLEN, LENEXT, DIST. split; intros E; discriminate E.
    - unfold EXLEN, FLAGS. discriminate.
    - rewrite Er. exact X6.
  Qed.

  (** from +0x81c: mode := EXLEN (InflGzOsA1.ios_mode_n / ios_mode_p), then EXLEN's code *)
  Lemma os_modeX : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s1 c r1 Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s1 c r1 Rb Mb T HD0 Hm HM C512 HX HF RG G25 G13 G29 G19 PIe SB0 MF0 Hp0 N4.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mb y <> None) by (intros y Hy; apply MS; lia).
    pose proof (ia_fs v _ _ 504 _ HM ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 488 _ HM ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as CF.
    cbn [is_flags iset_head w_s] in CF.
    assert (Cf : cell s6a_segs Mb (S + 28) 4 (is_flags s1 mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hf32 : 0 <= is_flags s1 mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (L1024 : Z.land (is_flags s1 mod 2 ^ 32) 1024 = Z.land (is_flags s1) 1024)
      by (apply land_mod32; [lia | reflexivity]).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    pose proof (lmemA_upd_mode v (mkW s1 c r1) Mb EXLEN C HM Hput1) as HM1.
    cbn [wset_s w_s] in HM1.
    pose proof (lmemA_rset v (mkW (iset_mode s1 EXLEN) c r1) (irset_bits (irset_hold r1 0) 0) _ HM1
                  eq_refl eq_refl eq_refl eq_refl eq_refl) as HM2.
    cbn [wset_r] in HM2.
    set (M1 := wbytes Mb (zw (S + 8)) (Z_to_le_bytes 4 16184)) in *.
    assert (T1 : ck_tabs_shz0 M1)
      by (exact (ck_tabs_w v C Mb (S + 8) (Z_to_le_bytes 4 16184) T ltac:(lia) ltac:(cbn; lia)
                   ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
    assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    assert (HX1 : LXA v (mkW (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0)))
      by exact (LXA_osX s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    assert (SB1 : same_blocksA (w_s w0) (iset_mode s1 EXLEN)).
    { eapply sbA_trans; [exact SB0 |]. unfold same_blocksA. cbn [iset_mode is_self_blk is_window_blk is_wbits].
      repeat split; reflexivity. }
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
    destruct (Z.eq_dec (Z.land (is_flags s1) 1024) 0) as [Hf|Hf].
    - assert (Hf' : Z.land (is_flags s1 mod 2 ^ 32) 1024 = 0) by (rewrite L1024; exact Hf).
      pose proof (ios_mode_n Mb Rb FA S (is_flags s1 mod 2 ^ 32)) as W. iaA_feed W.
      destruct W as (R2 & MS2 & B23 & B5 & B12 & FR2).
      fold M1 in MS2.
      destruct (exl_fromN v C RNG FP XC w0 M0 (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) R2 M1
                  T1 HD0 eq_refl HM2 C512_1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(cbn [ir_have irset_bits irset_hold]; iaA_keepr; exact G25)
                  ltac:(cbn [ir_hold irset_bits irset_hold]; exact B23)
                  ltac:(cbn [ir_bits irset_bits irset_hold]; exact B5)
                  ltac:(iaA_keepr; exact G29)
                  PIe ltac:(cbn [is_flags iset_mode]; exact Hf) SB1
                  ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(cbn [ir_next irset_bits irset_hold]; lia))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    - assert (Hf' : Z.land (is_flags s1 mod 2 ^ 32) 1024 <> 0) by (rewrite L1024; exact Hf).
      pose proof (ios_mode_p Mb Rb FA S (is_flags s1 mod 2 ^ 32)) as W. iaA_feed W.
      destruct W as (R2 & MS2 & B23 & B5 & B12 & FR2).
      fold M1 in MS2.
      destruct (exl_fromP v C RNG FP XC w0 M0 (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) R2 M1
                  T1 HD0 eq_refl HM2 C512_1 HX1
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(cbn [ir_have irset_bits irset_hold]; iaA_keepr; exact G25)
                  ltac:(cbn [ir_hold irset_bits irset_hold]; exact B23)
                  ltac:(cbn [ir_bits irset_bits irset_hold]; exact B5)
                  ltac:(iaA_keepr; exact G29)
                  ltac:(cbn [is_flags iset_mode]; exact B12)
                  PIe ltac:(cbn [is_flags iset_mode]; exact Hf) ltac:(cbn [ir_bits irset_bits]; lia) SB1
                  ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) Hp0 ltac:(cbn [ir_next irset_bits irset_hold]; lia))
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
  Qed.

  (** from +0x6fc after NEEDBITS(16), no record: next back into the cell 536 and head = NULL (ios_t0), the header crc,
      then os_modeX *)
  Lemma os_tailG : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r1 n0 R1 Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA2.ose v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)))
           R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s c r1 n0 R1 Mb T HD0 Hm HM C512 HX HH PIe Hck SB0 MF0 Hp0 N4.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof HH as (HF & G10 & G25 & G23 & G29 & RG & B16).
    cbn [w_r] in G10, G25, G23, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by first [ solve [ clear - X1; lia ] | lia_ar ].
    assert (G29' : getr R1 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact G29).
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as C48. cbn [is_head iset_head w_s] in C48.
    rewrite HD0 in C48.
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); first [ solve [ clear - Hy HFsp; lia ] | lia_ar ]).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* next back into the cell 536; head = NULL *)
    assert (Hin64 : 0 <= I0 + ir_next r1 < 2 ^ 64) by first [ solve [ clear - HI0 I47 HNI Rn Rh Rnh; lia ] | lia_ar ]. pose proof (ios_t0 Mb R1 FA S (I0 + ir_next r1)) as W. do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). repeat ia_feed1 W.
    destruct W as (R2 & MS2 & FR2).
    pose proof (lmemA_next v (mkW s c (irset_next r1 n0)) r1 Mb C HM eq_refl eq_refl eq_refl eq_refl
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as HMw.
    cbn [wset_r] in HMw.
    set (Mw := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in HMw, MS2.
    unshelve epose proof (ck_tabs_w v C Mb (FA + 536) (Z_to_le_bytes 8 (I0 + ir_next r1)) T _ _ _) as Tw.
    1: lia_ar.
    1: cbn; lia_ar.
    1: intros x Hx; cbn in Hx; left; first [ solve [ clear - Hx HFsp; lia ] | lia_ar ].
    fold Mw in Tw.
    assert (C512w : cell s6a_segs Mw (FA + 512) 8 (Z.shiftr (S + 108) 3))
      by (unfold Mw; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MFw : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 Mw).
    { eapply MFRAMEA_trans; [exact MF0 |]. unfold Mw.
      apply MFRAMEA_w.
      1: lia_ar.
      1: cbn; lia_ar.
      1: intros x Hx; cbn in Hx; left; first [ solve [ clear - Hx HFsp; lia ] | lia_ar ]. }
    (* flags byte 1, wrap, the frame cells, on Mw *)
    pose proof (la_sh _ _ _ HMw) as (Zsw & _).
    pose proof (la_sc _ _ _ HMw) as Scw.
    pose proof (isl_flags s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Scw) as CF. cbn [is_flags iset_head w_s] in CF.
    assert (Cf : cell s6a_segs Mw (S + 28) 4 (is_flags s mod 2 ^ 32)).
    { eapply cell_mod; [exact CF | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    set (fb := (is_flags s mod 2 ^ 32 / 2 ^ 8) mod 2 ^ 8).
    assert (Cfb : cell s6a_segs Mw (S + 28 + 1) 1 fb).
    { pose proof (cell_byte1 Mw (S + 28) _ Cf) as Cb. unfold fb.
      eapply cell_mod; [exact Cb | cbn; rewrite Z.mod_mod by lia; reflexivity]. }
    assert (Hfb : 0 <= fb < 256) by (unfold fb; apply Z.mod_pos_bound; lia).
    assert (E512 : Z.land fb 2 = 0 <-> Z.land (is_flags s) 512 = 0).
    { unfold fb. rewrite fb_512. rewrite land_mod32 by first [reflexivity | lia_ar]. reflexivity. }
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Scw) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs Mw (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs Mw 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    pose proof (ia_fs v _ _ 400 _ HMw ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof (ia_fs v _ _ 448 _ HMw ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HMw ltac:(unfold ia_fslots; ia_inl)) as C480.
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Eos : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (ir_hold r1) = iset_check s c1)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Eos. rewrite Eos in PIe.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Scw) as Cck.
      cbn [is_check iset_head w_s] in Cck.
      pose proof (ia_fs v _ _ 352 _ HMw ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ia_fs v _ _ 160 _ HMw ltac:(unfold ia_fslots; ia_inl)) as C160.
      pose proof (la_map_N _ _ _ HMw) as MN. unfold mapped, IA_NFR in MN.
      assert (WN1 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> Mw y <> None)
        by (intros y Hy; apply MN; lia).
      assert (Hfb2 : Z.land fb 2 <> 0) by (intros E; apply H512; apply E512; exact E).
      pose proof (ios_hc_on Mw R2 FA S fb (is_wrap s)) as W. iaA_feed W.
      specialize (W NF (ir_hold r1) ((S + 56) / 2 ^ 3) (is_check s)). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). repeat ia_feed1 W.
      destruct W as (R3 & MS3 & K1 & K10 & K11 & K12 & K22 & K20 & K26 & K19 & K13 & K15 & FR3).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HMw ltac:(lia) ltac:(cbn; lia) Hput1)
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1) as HM2.
      set (M2 := wbytes (wbytes Mw (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS3.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact Tw | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d ios_K (is_check s) T2 HM2 Hput1
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R4 & M3 & MS4 & A10 & A2 & FR4 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R4 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzLib.bytes2_val _ _). }
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480_3.
      pose proof (ia_fs v _ _ 448 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C448_3.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
        by (intros y Hy; apply MS3'; lia).
      pose proof (ios_hc_ret M3 R4 FA S FK c1 ((S + 56) / 2 ^ 3)) as W. iaA_feed W.
      destruct W as (R5 & MS5 & B1 & B15 & B13 & B29 & FR5).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1) as HM4. cbn [wset_s w_s] in HM4.
      pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
      assert (C512_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 512) 8
                         (Z.shiftr (S + 108) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 512 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C512w | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF4 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
      { eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| exact (MF3 (ir_put r1))].
        eapply MFRAMEA_trans; [exact MFw |]. unfold M2.
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      destruct (os_modeX w0 M0 (iset_check s c1) c r1 R5 _ T4 HD0 ltac:(cbn [is_mode iset_check]; exact Hm) HM4
                  C512_4 ltac:(exact HX)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(exact RG)
                  ltac:(iaA_keepr; exact G25) B13 ltac:(rewrite Z.shiftr_div_pow2 by lia; exact B29)
                  ltac:(iaA_keepr; exact K19) PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                        cbn [iset_check is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  MF4 Hp0 N4)
        as (R6 & M6 & pc6 & MS6 & POST).
      exists R6, M6, pc6. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)))). }
    all: assert (Eos : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (ir_hold r1) = s)
           by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Eos; rewrite Eos in PIe.
    all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw ios_C) Mw s6a_rom) (mkst R3 (zw ios_F) Mw s6a_rom)
                         /\ getr R3 19 = zw ((S + 28) / 2 ^ 3 + 2147450880) /\ getr R3 13 = zw (S + 28)
                         /\ getr R3 15 = zw (S + 8)
                         /\ (forall q, reg_in q [10; 11; 13; 15; 19]%bv = false -> getr R3 q = getr R2 q)).
    1: { assert (Hfb0 : Z.land fb 2 = 0) by (apply E512; exact H512).
         pose proof (ios_hc_off Mw R2 FA S fb (is_wrap s)) as W. iaA_feed W.
         destruct W as (R3 & MS3 & A19 & A13 & A15 & FR3).
         exists R3. split; [exact MS3|]. split; [exact A19|]. split; [exact A13|]. split; [exact A15|].
         intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { assert (Hfb2 : Z.land fb 2 <> 0) by (intros E; apply H512; apply E512; exact E).
         pose proof (ios_hc_w0 Mw R2 FA S fb (is_wrap s)) as W. iaA_feed W. exact W. }
    all: destruct MS3 as (R3 & MS3 & A19 & A13 & A15 & FR3).
    all: destruct (os_modeX w0 M0 s c r1 R3 Mw Tw HD0 Hm HMw C512w HX
                     ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption) RG
                     ltac:(iaA_keepr; exact G25) A13 ltac:(iaA_keepr; exact G29) A19 PIe SB0 MFw Hp0 N4)
           as (R4 & M4 & pc4 & MS4 & POST).
    all: exists R4, M4, pc4.
    all: split; [| exact POST].
    all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
  Qed.
End P12.

Theorem arm_OS_simAT_of : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA5.arm_EXTRA_coreAT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS.
Proof.
  intros XC. unfold InflArmN6a.arm_stmtA0TN. intros v RNG w Rb Mb NPw T HD0 C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_OS (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  destruct (ios_nb v C RNG FP s c r Rb Mb HM HF HV RG H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.arm_OS_run s c r r1 HN).
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) Mb HM eq_refl Ep Eo Er El) as HM1.
    cbn [wset_r] in HM1.
    assert (NI32 : 0 <= ca_NI v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (NO32 : 0 <= ca_NO v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (Hck : 0 <= is_check s < 2 ^ 64).
    { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
      pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
      unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
    destruct (os_tailG v C RNG FP XC (mkW s c r) Mb s c r1 (ir_next r) R1 Mb T HD0 Hm HM1 C512
                (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HH
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA3.pinvc_os_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; rewrite Ep; apply mfA_refl) ltac:(cbn [w_r]; lia) ltac:(InflNb6a.a7nb_in HH))
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite ios_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.arm_OS_leave s c r (mkW s c r1) HN).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
    pose proof (lmemA_next v (mkW s c r) r1 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia)) as HMw.
    cbn [wset_r] in HMw.
    exists R1, (wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))), pca_leave.
    split; [rewrite ios_A_eq; exact MS1|].
    cbn [arm_postA]. split; [reflexivity|].
    split.
    + unfold loop_postA.
      split; [exists (ir_ret r1); cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.lfix w_r];
              assert (Eta : forall r', LMEMA v (mkW s c r')
                                         (wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1)))
                               -> LMEMA v (mkW s c (irset_ret r' (ir_ret r')))
                                        (wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))))
                by (intros [] H; exact H);
              exact (Eta r1 HMw)|].
      split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
      split; [apply sbA_refl | exact LR].
    + cbn [w_r]. rewrite Ep.
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia].
Qed.
End FXG.
