                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                                                  
                                                                                                                      
                                                                                                                        
                                                                                                    
                                                                                                        
                                                                                                                       
                                                                                                               
                                                                                                                      
                                                                
                                                                                                            
                                                                            
                                                                                                      
                                                                                                              
                                                                                                      
                                                                                                                                                                                                    
                                                                                                                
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AdlNullF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CkNullPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA11.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].
Local Ltac feed_arith :=
  lazymatch goal with
  | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac | |- _ < _ <= _ => idtac
  | |- _ < _ < _ => idtac | |- @eq Z _ _ => idtac | |- ~ (@eq Z _ _) => idtac | |- _ \/ _ => idtac
  end; first [ (hide_disj17; lia) | lia ].
Local Ltac feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ =>
      match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | feed_arith | (iaA_keepr; feed_arith)
                                       | eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)];
               specialize (W H); clear H
  end.

                                                                                               
Lemma isl_upd_wbitsA : forall segs LF DF mem S p s x,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars segs LF DF mem S p s -> 0 <= S -> S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_SIZE <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars segs LF DF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 68)) (Z_to_le_bytes 4 x)) S p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wbits s x).
Proof.
  intros segs LF DF mem S p s x H HS0 HS1.
  exact (fields_write_field segs mem S _ _ isl_SIZE 10 68 4%nat x H eq_refl                                              
           ltac:(vm_compute; reflexivity) isl_layout_within HS0 HS1).
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section P5.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Lemma lmemA_upd_wbitsA : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 68)) (Z_to_le_bytes 4 x)).
  Proof using C.
    intros w M x HM Hput. pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    apply (lmemA_sfield v w _ M _ _ C HM);
      [ left; rewrite length_Z_to_le_bytes'; lia_h17
      | exact (isl_upd_wbitsA s6a_segs IA_LENFIX IA_DISTFIX M S (ISP ZP WB) (iset_head (w_s w) (ca_hd v)) x
                 (la_sc _ _ _ HM) ltac:(lia_h17) ltac:(unfold isl_SIZE; lia_h17))
      | reflexivity | reflexivity | reflexivity | reflexivity | exact Hput ].
  Qed.

                                                                       
  Lemma mfA_stk : forall p M M' k, 0 < k < 2048 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP (8 * k)) M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p M M'.
  Proof using C.
    intros p M M' k Hk AG GR.
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    unfold IA_CSTK, HIGHMEM_LO in *.
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia_h17).
    split; [lia_h17|]. split; [exact GR|].
    intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AG. intros Hin.
    pose proof (stkk_out_sub CSP k (bv_unsigned x) Hm8 ltac:(lia_h17) Hk Hin) as H'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out in H'. cbn [in_franges] in H'.
    unfold IA_CSTK in X3, X4.
    destruct H' as [H'|[H'|[]]]; [apply X3; lia_h17 | apply X4; lia_h17].
  Qed.

                                      
  Lemma LXA_hok : forall s c r r' len mode, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> 8 <= len <= 15 ->
    (mode = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE \/ mode = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_dmax (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wbits s len else s)
                                                             (2 ^ len)) 0) 1) mode)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c 1) r').
  Proof.
    intros s c r r' len mode HX Hw Hl Hm Ei Er. unfold LXA in *.
    cbn [w_s w_c w_r] in *.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
      cbn [iset_mode iset_check iset_flags iset_dmax iset_wbits icset_adler is_wrap is_wbits is_mode is_flags
           is_havedict is_back ic_msg].
    - split; [destruct X1 as [[A|(B & _)]|D]; [left; left; exact A | lia_h17 | right; exact D]|].
      split; [split; [right; lia_h17 | destruct X2b as [W|(W1 & _)]; [left; exact W | lia_h17]]|].
      split; [destruct Hm as [-> | ->]; unfold live_modeA, TYPE, DICTID, SYNC; lia_h17|].
      split; [left; reflexivity|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [destruct Hm as [-> | ->]; unfold bk_okA, TYPE, DICTID, LENEXT, DIST; split; intros E; discriminate E
             | destruct Hm as [-> | ->]; unfold TYPE, DICTID, FLAGS; intros E; discriminate E].
    - split; [destruct X1 as [[A|(B & _)]|D]; [left; left; exact A | lia_h17 | right; exact D]|].
      split; [split; [destruct X2a as [(W0 & _)|W]; [lia_h17 | right; exact W] | exact X2b]|].
      split; [destruct Hm as [-> | ->]; unfold live_modeA, TYPE, DICTID, SYNC; lia_h17|].
      split; [left; reflexivity|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [destruct Hm as [-> | ->]; unfold bk_okA, TYPE, DICTID, LENEXT, DIST; split; intros E; discriminate E
             | destruct Hm as [-> | ->]; unfold TYPE, DICTID, FLAGS; intros E; discriminate E].
  Qed.

  Local Ltac cwo := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia_h17 | cbn; lia_h17 | lia_h17 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia_h17
                                             | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; cbn; lia_h17].

                                                                           
  Lemma lmemA_ck1 : forall s c r M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check s 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c 1) r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv3a.lv_memK M ZP S 1).
  Proof using C.
    intros s c r M HM Hput.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (lmemA_upd_check v (mkW s c r) M 1 C HM ltac:(cbn [w_r]; exact Hput)) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    set (MK := wbytes M (zw (S + 40)) (Z_to_le_bytes 8 1)) in K1.
    pose proof (icset_adler_fieldsA c 1) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    pose proof (la_zs _ _ _ K1) as (Y0 & Y8 & Y16 & Y24 & Y32 & Y40 & (ma & Ym & Yok) & Y56 & Y64 & Y72 & Y80 & Y96 & Y88).
    cbn [w_c] in Y0, Y8, Y16, Y24, Y32, Y40, Ym, Y56, Y64, Y72, Y80, Y96, Y88.
    assert (HZ : izsA v (lv_memK M ZP S 1) (icset_adler c 1)).
    { unfold izsA, lv_memK. fold MK. rewrite E1, E2, E3, E4, E7, E8, E9, E10, E11.
      split; [cwo; exact Y0|]. split; [cwo; exact Y8|]. split; [cwo; exact Y16|]. split; [cwo; exact Y24|].
      split; [cwo; exact Y32|]. split; [cwo; exact Y40|]. split; [exists ma; split; [cwo; exact Ym | exact Yok]|].
      split; [cwo; exact Y56|]. split; [cwo; exact Y64|]. split; [cwo; exact Y72|]. split; [cwo; exact Y80|].
      split; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | cwo; exact Y88]. }
    assert (HO : forall x : word, ~ (ZP <= bv_unsigned x < ZP + 112) -> lv_memK M ZP S 1 x = MK x).
    { intros x Hx. unfold lv_memK. fold MK. rewrite wbytes_inside by (rewrite ?length_Z_to_le_bytes'; cbn; lia_h17).
      reflexivity. }
    pose proof (lmemA_zw v (mkW (iset_check s 1) c r) (icset_adler c 1) MK (lv_memK M ZP S 1) C K1 HO
                  ltac:(intros x Hx; unfold lv_memK; fold MK; apply wbytes_grows; exact Hx)
                  ltac:(cbn [w_r]; exact Hput) ltac:(cbn [w_c]; exact E5) ltac:(cbn [w_c]; exact E6) HZ) as K2.
    cbn [wset_c w_s w_r] in K2. exact K2.
  Qed.

                                                                                                                   
                                       
                                                    
  Definition hd_okw (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_dmax
           (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wbits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
           (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) 1)
           (if negb (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4) 512 =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE))
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c 1)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 - 4)) 0) 0).

  Lemma hd_okC : forall s c r r1 (Rb : bvmap 5 word) (Mb : word -> option byte) R1 R3,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 = 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA10.hd_pre v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) (hd_okw s c r1) Rb Mb Mb R' M'.
  Proof using C FP.
    intros s c r r1 Rb Mb R1 R3 HE Hw W1 Hd Hm Hl15 Hwk MS3 FR3 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _).
    destruct (hd_mpreC v RNG FP s c r1 (mkW s c r) Rb Mb R1 R3 Hw W1 Hd MS3 FR3 HM HH) as (R4 & MS4 & FR4).
    unfold hd_okw.
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    assert (Hput0 : 0 <= ir_put r <= NO) by lia_h17.
    pose proof (Z.mod_pos_bound (ir_hold r1 / 2 ^ 4) (2 ^ 4) ltac:(lia_h17)) as Bm.
    assert (Hlen : 8 <= ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15) by lia_h17.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (isl_wbits s6a_segs _ _ _ S _ _ (la_sc _ _ _ HM)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    assert (Hwb : 0 <= is_wbits s < 2 ^ 31) by lia_h17.
    pose proof (ia_fs v _ _ 32 _ HM ltac:(unfold ia_fslots; ia_inl)) as C32.
    pose proof (ia_fs v _ _ 40 _ HM ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (WS : forall y : word, S + 28 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
    assert (L4 : forall z, Z.of_nat (length (Z_to_le_bytes 4 z)) = 4) by (intros z; reflexivity).
    assert (L8 : forall z, Z.of_nat (length (Z_to_le_bytes 8 z)) = 8) by (intros z; reflexivity).
                                                                                                             
                                                                                                         
    assert (OKW : exists R5 R6 M2, mstepsF s6a_segs RNG (mkst R4 (zw ihd_M) Mb s6a_rom) (mkst R6 (zw ihd_ADL) M2 s6a_rom)
       /\ (forall q, reg_in q [10; 11; 13; 14; 15]%bv = false -> getr R5 q = getr R4 q)
       /\ getr R6 1 = zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x46e8))
       /\ getr R6 10 = zw 0 /\ getr R6 11 = zw 0 /\ getr R6 12 = zw 0
       /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R6 q = getr R5 q)
       /\ LMEMA v (mkW (iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)
                                               else s) (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) c r) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) Mb M2).
    { pose proof (Z.pow_le_mono_r 2 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) 15 ltac:(lia_h17) ltac:(lia_h17)) as P15.
      pose proof (Z.pow_pos_nonneg 2 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) ltac:(lia_h17)) as P0'.
      assert (Hl7 : ir_hold r1 / 2 ^ 4 mod 2 ^ 4 <= 7) by lia_h17.
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      -                                                                                                           
        pose proof (ihd_wok0 Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
        feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. specialize (W (is_wbits s)). repeat (feed1 W).
        destruct W as (R5 & MS5 & B10 & FR5).
        assert (B10' : getr R5 10 = zw (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 - 8)) by (rewrite B10; f_equal; lia_h17).
        pose proof (lmemA_upd_wbitsA (mkW s c r) Mb (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) HM Hput0) as K1.
        cbn [wset_s w_s] in K1.
        pose proof (la_sh _ _ _ K1) as (Zs1 & _).
        pose proof (ia_fs v _ _ 32 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C32'.
        pose proof (ia_fs v _ _ 448 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C448'.
        pose proof (la_map_S _ _ _ K1) as MS1'. unfold mapped in MS1'.
        assert (WS' : forall y : word, S + 28 <= bv_unsigned y < S + 72 ->
                      wbytes Mb (zw (S + 68)) (Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) y <> None)
          by (intros y Hy; apply MS1'; lia_h17).
        pose proof (ihd_ok (wbytes Mb (zw (S + 68)) (Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) R5 FA S
                      (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as W2.
        repeat (feed1 W2).
        destruct W2 as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v _ _ (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) C K1 Hput0) as K2.
        cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput0) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17].
      - assert (Hge : ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= is_wbits s)
          by (destruct Hwk as [Z0|G]; [contradiction | exact G]).
        pose proof (ihd_wok Mb R4 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W.
        repeat (feed1 W). specialize (W (is_wbits s)). repeat (feed1 W).
        destruct W as (R5 & MS5 & B10 & FR5).
        assert (B10' : getr R5 10 = zw (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 - 8)) by (rewrite B10; f_equal; lia_h17).
        pose proof (ihd_ok Mb R5 FA S (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) as W2.
        repeat (feed1 W2).
        destruct W2 as (R6 & MS6 & D1 & D10 & D11 & D12 & FR6).
        pose proof (lmemA_upd_dmax v (mkW s c r) Mb (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8)) C HM Hput0) as K2.
        cbn [wset_s w_s] in K2.
        pose proof (lmemA_upd_flags v _ _ 0 C K2 Hput0) as K3. cbn [wset_s w_s] in K3.
        exists R5, R6. eexists. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)|].
        split; [exact FR5|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|]. split; [exact FR6|].
        split; [exact K3|].
        eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
        apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]. }
    destruct OKW as (R5 & R6 & M2 & MS6 & FR5 & D1 & D10 & D11 & D12 & FR6 & HM2 & MF2).
    set (s3 := iset_flags (iset_dmax (if is_wbits s =? 0 then iset_wbits s (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
                                     (2 ^ (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) in HM2.
                                                                                      
    pose proof (la_sh _ _ _ HM2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk2).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; lia_h17).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia_h17).
    assert (A2' : reg_get R6 2 = zw CSP) by (change (reg_get R6 2) with (getr R6 2); iaA_keepr; exact F2).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CkNullPfA.adler32_null_run6aF_ok RNG M2 R6 CSP
                (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x46e8)))
                ltac:(unfold ADLER_FR6A, IA_CSTK, HIGHMEM_LO in *; lia_h17) ltac:(lia_h17)
                ltac:(intros x Hx; apply (la_map_cs _ _ _ HM2); unfold ADLER_FR6A, IA_CSTK in *; lia_h17)
                (la_inv _ _ _ HM2) (proj1 (la_rt _ _ _ HM2))
                ltac:(unfold ADLER_FR6A; exact (proj2 (stkk_split M2 CSP 22 Hm8 H16 ltac:(lia_h17) Stk2)))
                ltac:(apply ret_ok_even; reflexivity) D1 A2' D11 D12 Rimg
                ltac:(eapply rng_sub; [exact Rcs | unfold ADLER_FR6A, IA_CSTK in *; lia_h17
                                      | unfold ADLER_FR6A, IA_CSTK in *; lia_h17]))
      as (R7 & M3 & MS7 & A10 & A2 & FR7 & AG7 & GR7 & INV7 & STK7).
    pose proof (lmemA_stk v (mkW s3 c r) M2 M3 22 C HM2 ltac:(lia_h17) AG7 GR7 INV7 STK7 Hput0) as HM3.
    pose proof (mfA_stk (ir_put r) M2 M3 22 ltac:(lia_h17) AG7 GR7) as MF3.
                                                                                                            
    pose proof (la_sh _ _ _ HM3) as (Zs3 & Zz3 & _).
    pose proof (ia_fs v _ _ 328 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C328.
    pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 504 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504; unfold SHB in C504.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_Z _ _ _ HM3) as MZ3. unfold mapped in MZ3.
    pose proof (la_map_f _ _ _ HM3) as MF3m. unfold mapped in MF3m.
    assert (WS3 : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M3 y <> None) by (intros y Hy; apply MS3'; lia_h17).
    assert (WZ3 : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M3 y <> None)
      by (intros y Hy; apply MZ3; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M3 y <> None)
      by (intros y Hy; apply MF3m; lia_h17).
    assert (A10' : getr R7 10 = zw 1) by exact A10.
    set (mode := if negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0) then DICTID else TYPE).
    assert (Em : mode = (if Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0 then 16191 else 16189))
      by (unfold mode; destruct (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0); reflexivity).
    pose proof (ihd_after M3 R7 FA S ZP FK (ir_hold r1) (I0 + ir_next r1) (ir_have r1)) as W.
    repeat (feed1 W). specialize (W mode Em).
    destruct W as (R8 & MS8 & E1 & E15 & E17 & E23 & E5 & FR8).
                                                                                                
    pose proof (lmemA_ck1 s3 c r M3 HM3 Hput0) as K2.
    pose proof (lmemA_upd_mode v (mkW (iset_check s3 1) (icset_adler c 1) r) _ mode C K2 Hput0) as K3.
    cbn [wset_s w_s] in K3.
    set (r' := irset_bits (irset_hold (irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ 4)) (ir_bits r1 - 4)) 0) 0).
    pose proof (lmemA_next v _ r' _ C K3 Ep Eo Er El Hput0) as K4. cbn [wset_r] in K4.
    pose proof (LXA_hok s c r r' (ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) mode HX ltac:(lia_h17) Hlen
                  ltac:(unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0)); [right | left]; reflexivity)
                  Ei Er) as HX4.
    exists R8, (wbytes (wbytes (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                               (zw (S + 8)) (Z_to_le_bytes 4 mode))
                       (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
    unfold hd_pre.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS4
                    (mstepsF_trans s6a_segs RNG _ _ _ MS6 (mstepsF_trans s6a_segs RNG _ _ _ MS7 MS8)))|].
    split; [exact K4|]. split; [exact HX4|].
    split; [unfold LFIXA; iaA_keepr; repeat split; first [exact E15 | exact E1 | assumption]|].
    split; [exact E17|]. split; [exact E23|]. split; [exact E5|].
    split; [cbn [w_s is_mode iset_mode]; unfold mode; destruct (negb (Z.land (ir_hold r1 / 2 ^ 4) 512 =? 0));
            unfold HEAD, DICTID, TYPE, MEM; lia_h17|].
    split; [change (0 <= ir_put r1 <= NO); lia_h17|].
    split; [change (0 <= ir_next r1 <= NI); lia_h17|].
    split; [unfold same_blocksA; cbn [w_s];
            destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
            cbn [iset_mode iset_check iset_flags iset_dmax iset_wbits is_self_blk is_window_blk is_wbits];
            (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia_h17 | reflexivity]|].
    split; [exact Ep|].
    cbn [w_r].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; left; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; right; lia_h17]].
    eapply MFRAMEA_trans;
      [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
    eapply MFRAMEA_trans; [| exact MF3].
    exact MF2.
  Qed.

                                                                                                          
  Lemma hd_okP : forall s c r r1 (Rb : bvmap 5 word) (Mb : word -> option byte) R1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 1 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) mod 31 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 4 = 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= 15 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) ->
    (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 2 = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 <> 35615) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_check (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_dmax
                            (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_wbits s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8) else s)
                            (2 ^ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4 mod 2 ^ 4 + 8))) 0) 1)
                            (if negb (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4) 512 =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DICTID else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TYPE))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_adler c 1)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 / 2 ^ 4)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 - 4)) 0)
                                     0)))
           R' M' pc'.
  Proof using C FP.
    intros s c r r1 Rb Mb R1 HD0 HE Hw W1 Hd Hm Hl15 Hwk Hng MS1 HH Ep Eo Er Ei El.
    destruct (hd_zpre v C RNG FP s c r r1 Rb Mb R1 HD0 HE Hw Hng MS1 HH) as (R3 & MS3 & FR3).
    destruct (hd_okC s c r r1 Rb Mb R1 R3 HE Hw W1 Hd Hm Hl15 Hwk MS3 FR3 HH Ep Eo Er Ei El) as (R' & M' & HP).
    apply (hd_pre_post v C RNG FP _ (hd_okw s c r1) Rb Mb Mb R' M' HP).
    apply MFRAMEA_refl.
  Qed.

                                                                                                                 
                                                                                                                   
                                                                
End P5.
End FXG.
