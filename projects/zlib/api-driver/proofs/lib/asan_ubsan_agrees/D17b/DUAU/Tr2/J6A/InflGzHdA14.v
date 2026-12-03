                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                                                  
                                                                                                                   
                                                                                                     
                                                                                                        
                                                                                                                 
                                                                                                                       
                                                                                                                   
                          
                                                                                                                    
                                                     
                                                                                                                
                                                                                                                  
                                                                                            
                                                                                                                                                                                                    
                                                                                                                 
                                                                                                                     
                                                                                                                     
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzHd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section P6.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                  
  Lemma wrap_gz : forall wrap, 0 < wrap < 8 -> Z.land wrap 2 <> 0 -> wrap = 2 \/ wrap = 3 \/ wrap = 6 \/ wrap = 7.
  Proof.
    intros wrap Hw W2.
    assert (E : wrap = 1 \/ wrap = 2 \/ wrap = 3 \/ wrap = 4 \/ wrap = 5 \/ wrap = 6 \/ wrap = 7) by lia_h17.
    destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]]; first [lia_h17 | exfalso; apply W2; reflexivity].
  Qed.

                                        
  Lemma LXA_hgz : forall s c r r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 2 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS) c r').
  Proof.
    intros s c r r' HX Hw W2 Ei Er.
    pose proof (wrap_gz (is_wrap s) Hw W2) as Wg.
    unfold LXA in *. cbn [w_s w_c w_r] in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz.
    destruct HX as (X1 & (X2a & X2b) & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
      cbn [iset_mode iset_check iset_wbits is_wrap is_wbits is_mode is_flags is_havedict is_back ic_msg].
    - split; [right; exact Wg|].
      split; [split; [right; lia_h17 | destruct X2b as [W|(W1 & _)]; [left; exact W | lia_h17]]|].
      split; [unfold live_modeA, FLAGS, SYNC; lia_h17|].
      split; [destruct X4 as [F|[(F & _)|[(F & _)|(_ & F)]]];
              [left; exact F | right; right; right; split; [exact Wg | lia_h17] | lia_h17
              | right; right; right; split; [exact Wg | exact F]]|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [unfold bk_okA, FLAGS, LENEXT, DIST; split; intros E; discriminate E | intros _; exact Wg].
    - split; [right; exact Wg|].
      split; [split; [destruct X2a as [(W0 & _)|W]; [lia_h17 | right; exact W] | exact X2b]|].
      split; [unfold live_modeA, FLAGS, SYNC; lia_h17|].
      split; [destruct X4 as [F|[(F & _)|[(F & _)|(_ & F)]]];
              [left; exact F | right; right; right; split; [exact Wg | lia_h17] | lia_h17
              | right; right; right; split; [exact Wg | exact F]]|].
      split; [rewrite Ei; exact X5|]. split; [rewrite Er; exact X6|]. split; [exact X7|]. split; [exact X8|].
      split; [unfold bk_okA, FLAGS, LENEXT, DIST; split; intros E; discriminate E | intros _; exact Wg].
  Qed.

                                       
  Lemma gz_c1 : forall d : list byte, d = Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd 0 (map (fun b : byte => bv_unsigned b) d)
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_upd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icrc32_init [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 35615; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap8 (Z.shiftr 35615 8)].
  Proof. intros d ->. unfold icrc32_init. f_equal; vm_compute; reflexivity. Qed.

                        
  Lemma hd_gzP : forall s c r r1 (Rb : bvmap 5 word) (Mb : word -> option byte) R1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ENTRYA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb Mb -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) 2 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 = 35615 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA1.ihd_T) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA8.hde v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP.
    intros s c r r1 Rb Mb R1 T HE Hw W2 Hg MS1 HH Ep Eo Er Ei El.
    pose proof HE as (HM & HX & _).
    pose proof HX as (_ & (X2a & _) & _). cbn [w_s] in X2a.
    pose proof HH as (HF & G26 & G23 & G20 & G12 & G13 & G29 & RG & B16).
    cbn [w_r] in G26, G23, G20, G12, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof (ia_FK v C) as HFK.
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia_h17) ltac:(lia_h17)); lia_h17).
    assert (Hput : 0 <= ir_put r <= NO) by lia_h17.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
    assert (L4 : forall z, Z.of_nat (length (Z_to_le_bytes 4 z)) = 4) by (intros z; reflexivity).
    assert (L8 : forall z, Z.of_nat (length (Z_to_le_bytes 8 z)) = 8) by (intros z; reflexivity).
                                                             
    pose proof (ihd_t0_gz Mb R1 (is_wrap s) (ir_hold r1)) as W. repeat (feed1 W).
    destruct W as (R2 & MS2 & FR2).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (isl_wbits s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C56.
    cbn [is_wbits iset_head w_s] in C56.
    assert (Hwb : 0 <= is_wbits s < 2 ^ 31) by lia_h17.
    pose proof (ia_fs v _ _ 40 _ HM ltac:(unfold ia_fslots; ia_inl)) as C40.
    pose proof (la_map_S _ _ _ HM) as MSm. unfold mapped in MSm.
    assert (W56 : forall y : word, S + 68 <= bv_unsigned y < S + 72 -> Mb y <> None) by (intros y Hy; apply MSm; lia_h17).
                                                        
    assert (G1W : exists R3 M2, mstepsF s6a_segs RNG (mkst R2 (zw ihd_G) Mb s6a_rom) (mkst R3 (zw ihd_CRC) M2 s6a_rom)
       /\ getr R3 1 = zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21fc))
       /\ getr R3 10 = zw 0 /\ getr R3 11 = zw 0 /\ getr R3 12 = zw 0
       /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R3 q = getr R2 q)
       /\ LMEMA v (mkW (if is_wbits s =? 0 then iset_wbits s 15 else s) c r) M2
       /\ MFRAMEA v (ir_put r) (ir_put r) Mb M2 /\ ck_tabs_shz0 M2).
    { destruct (Z.eqb_spec (is_wbits s) 0) as [Hw0|Hw0].
      - pose proof (ihd_g1_w0 Mb R2 FA S (is_wbits s)) as W. repeat (feed1 W).
        destruct W as (R3 & MS3 & D1 & D10 & D11 & D12 & FR3).
        pose proof (lmemA_upd_wbitsA v C (mkW s c r) Mb 15 HM Hput) as K1. cbn [wset_s w_s] in K1.
        exists R3. eexists. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|].
        split; [exact FR3|]. split; [exact K1|].
        split; [apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]|].
        exact (ck_tabs_w v C Mb (S + 68) (Z_to_le_bytes 4 15) T ltac:(lia_h17) ltac:(rewrite L4; lia_h17)
                 ltac:(intros x Hx; rewrite L4 in Hx; right; right; right; lia_h17)).
      - pose proof (ihd_g1_wn Mb R2 FA S (is_wbits s)) as W. repeat (feed1 W).
        destruct W as (R3 & MS3 & D1 & D10 & D11 & D12 & FR3).
        exists R3, Mb. split; [exact MS3|].
        split; [exact D1|]. split; [exact D10|]. split; [exact D11|]. split; [exact D12|].
        split; [exact FR3|]. split; [exact HM|]. split; [apply MFRAMEA_refl | exact T]. }
    destruct G1W as (R3 & M2 & MS3 & D1 & D10 & D11 & D12 & FR3 & HM2 & MF2 & T2).
    set (s1 := if is_wbits s =? 0 then iset_wbits s 15 else s) in HM2.
                             
    destruct (gz_crcnull_callA v C RNG FP (mkW s1 c r) R3 M2
                (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x21fc)) HM2 Hput
                ltac:(apply ret_ok_even; reflexivity) D1 ltac:(iaA_keepr; exact F2) D11)
      as (R4 & M3 & MS4 & E10 & E2 & FR4 & HM3 & MF3 & T3f).
    pose proof (T3f T2) as T3.
                                                                        
    pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
    pose proof (ia_fs v _ _ 160 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C160.
    pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352.
    pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
    pose proof (la_map_N _ _ _ HM3) as MN3. unfold mapped, IA_NFR in MN3.
    assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None) by (intros y Hy; apply MS3'; lia_h17).
    assert (WN3 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M3 y <> None) by (intros y Hy; apply MN3; lia_h17).
    pose proof (ihd_g2 M3 R4 FA S NF 0) as W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W.
    destruct W as (R5 & MS5 & H1 & H10 & H11 & H12 & H19 & FR5).
    pose proof (lmemA_upd_check v (mkW s1 c r) M3 icrc32_init C HM3 Hput) as K1. cbn [wset_s w_s] in K1.
    pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 31) K1 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput) as K2.
    pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 139) K2 ltac:(lia_h17) ltac:(cbn; lia_h17) Hput) as K3.
    set (M4 := wbytes (wbytes (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 icrc32_init)) (zw (NF + 32))
                              (Z_to_le_bytes 1 31)) (zw (NF + 33)) (Z_to_le_bytes 1 139)) in K3.
    assert (T4 : ck_tabs_shz0 M4).
    { unfold M4.
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [| lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17].
      apply (ck_tabs_w v C); [exact T3 | lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; right; right; lia_h17]. }
    assert (Hrdn : rdn s6a_segs M4 (zw (NF + 32)) 2 = Some (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139)).
    { apply rdn2_cellsA; [lia_h17 | lia_h17 | |].
      - unfold M4. apply cell_write_other; [apply cell_write_same; [lia_h17 | cbn; lia_h17] | lia_h17 | cbn; lia_h17 | lia_h17 | cbn; lia_h17
                                           | left; cbn; lia_h17].
      - unfold M4. replace (NF + 32 + 1) with (NF + 33) by lia_h17. apply cell_write_same; [lia_h17 | cbn; lia_h17]. }
    destruct (gz_crc_callA v C RNG FP (mkW (iset_check s1 icrc32_init) c r) R5 M4
                (Z_to_le_bytes 1 31 ++ Z_to_le_bytes 1 139)
                (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x2244)) 0 T4 K3 Hput
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia_h17) ltac:(cbn; lia_h17) Hrdn H1
                ltac:(iaA_keepr; exact F2) H10 H11 H12)
      as (R6 & M5 & MS6 & A10 & A2 & FR6 & HM5 & MF5 & T5).
    rewrite (gz_c1 _ eq_refl) in A10.
    set (c1 := icrc32_upd icrc32_init [wrap8 35615; wrap8 (Z.shiftr 35615 8)]) in A10.
    assert (Hc1 : 0 <= c1 < 2 ^ 64).
    { unfold c1. apply InflateInvRun.icrc32_upd_range. vm_compute. repeat constructor; discriminate. }
                                                                                                               
    pose proof (la_sh _ _ _ HM5) as (Zs5 & _).
    pose proof (ia_fs v _ _ 352 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C352'.
    pose proof (ia_fs v _ _ 408 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C408.
    pose proof (ia_fs v _ _ 480 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fs v _ _ 504 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504; unfold SHB in C504.
    pose proof (ia_fs v _ _ 488 _ HM5 ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (la_map_S _ _ _ HM5) as MS5'. unfold mapped in MS5'.
    pose proof (la_map_f _ _ _ HM5) as MF5m. unfold mapped in MF5m.
    assert (WS5 : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M5 y <> None) by (intros y Hy; apply MS5'; lia_h17).
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M5 y <> None)
      by (intros y Hy; apply MF5m; lia_h17).
    pose proof (ihd_g3 M5 R6 FA S FK c1 (I0 + ir_next r1) (ir_have r1)) as W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W. feed1 W.
    destruct W as (R7 & MS7 & B1 & B15 & B23 & B5 & B17 & FR7).
                                                                                  
    pose proof (lmemA_upd_check v (mkW (iset_check s1 icrc32_init) c r) M5 c1 C HM5 Hput) as K4.
    cbn [wset_s w_s] in K4.
    pose proof (lmemA_upd_mode v _ _ FLAGS C K4 Hput) as K5. cbn [wset_s w_s] in K5.
    set (r' := irset_bits (irset_hold r1 0) 0).
    pose proof (lmemA_next v _ r' _ C K5 Ep Eo Er El Hput) as K6. cbn [wset_r] in K6.
    pose proof (LXA_hgz s c r r' HX Hw W2 Ei Er) as HX6.
    apply (hd_disp v C RNG FP (mkW s c r) (mkW (iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz s) FLAGS) c r') Rb Mb R7
             (wbytes (wbytes (wbytes M5 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (zw (S + 8)) (Z_to_le_bytes 4 16181))
                     (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1)))).
    - exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
               (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                 (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7)))))).
    - exact K6.
    - exact HX6.
    - unfold LFIXA. iaA_keepr. repeat split; first [exact B15 | exact B1 | assumption].
    - exact B17.
    - exact B23.
    - exact B5.
    - cbn [w_s is_mode iset_mode]. unfold HEAD, FLAGS, MEM. lia_h17.
    - change (0 <= ir_put r1 <= NO). lia_h17.
    - change (0 <= ir_next r1 <= NI). lia_h17.
    - unfold same_blocksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzHd1.hd_gz. cbn [w_s].
      destruct (Z.eqb_spec (is_wbits s) 0) as [Hz|Hz];
        cbn [iset_mode iset_check iset_wbits is_self_blk is_window_blk is_wbits];
        (split; [reflexivity|]); (split; [reflexivity|]); [rewrite Hz; lia_h17 | reflexivity].
    - exact Ep.
    - cbn [w_r].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L4; lia_h17 | intros x Hx; rewrite L4 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF5 (ir_put r))].
      unfold M4.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia_h17 | cbn; lia_h17 | intros x Hx; cbn in Hx; right; left; lia_h17]].
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia_h17 | rewrite L8; lia_h17 | intros x Hx; rewrite L8 in Hx; right; right; right; left; lia_h17]].
      eapply MFRAMEA_trans; [| exact (MF3 (ir_put r))].
      exact MF2.
  Qed.
End P6.
End FXG.
