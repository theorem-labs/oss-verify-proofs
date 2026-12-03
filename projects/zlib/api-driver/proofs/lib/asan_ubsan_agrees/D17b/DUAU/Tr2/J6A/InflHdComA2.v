                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                        
                                                                                                                
                                                                                                                   
                                                                                                            
                                                                                                 
                                                                                                                    
                                            
                                                                                                                    
                                                                                                                    
                                                            
                                                                                                                    
                                                                                                                    
                                                                                                          
                                                                                                      
                                                     
                                                                                                                      
                                                                                                                   
                                                                                                                     
                                                                                                                     
                
                                                                                                   
                                                            
                                                                                                                
                                                                                                                      
                                                                                                                
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdCom2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

                                                        
Lemma win_shad_sub : forall RNG p n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG p n -> 0 <= p -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (p / 2 ^ 3 + 2147450880) ((p + n - 1) / 2 ^ 3 - p / 2 ^ 3 + 1).
Proof.
  intros RNG p n W Hp Hn. pose proof (A_ientF.wsr_shF RNG p n Hp Hn W) as K.
  eapply rng_sub; [exact K | |]; rewrite ShadowSym.shadow_of_div; unfold nshz; rewrite ?Z.shiftr_div_pow2 by lia_h17;
    change (2 ^ 3) with 8; [lia_h17 | rewrite Z2Nat.id by (Z.div_mod_to_equations; lia_h17); lia_h17].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HL.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                                                                    
                                                                                                                  
                                              
  Definition cmhI (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (M0 : word -> option byte)
             (len : Z) (buf : option (list Z)) (Mb : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length s len) c r) Mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_comment g0 buf)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 Mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hbuf_kept (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g0) buf /\ 0 <= len < 2 ^ 32
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3).

                                                                                                                     
                                                                      
  Definition frkA (Mb M1 : word -> option byte) : Prop :=
    forall o x, 0 <= o -> o + 8 <= 672 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + o) 8 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + o) 8 x.

  Lemma frkA_refl : forall Mb, frkA Mb Mb.
  Proof using. intros Mb o x _ _ Cx. exact Cx. Qed.

  Lemma frkA_trans : forall Ma Mb Mc, frkA Ma Mb -> frkA Mb Mc -> frkA Ma Mc.
  Proof using. intros Ma Mb Mc K1 K2 o x Ho1 Ho2 Cx. exact (K2 o x Ho1 Ho2 (K1 o x Ho1 Ho2 Cx)). Qed.

  Local Ltac cml_close :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXcp; repeat match goal with |- _ /\ _ => split end;
    first [ (iaA_keepr; assumption) | match goal with |- ?G => idtac "CML" G end ].

                                                   
  Lemma cmh_A : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (k len : Z) (buf : option (list Z)) hb g0
                       (Rb : bvmap 5 word) (M0 Mb : word -> option byte),
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= k < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmL v r k Rb ->
    cmhI s c r hb g0 M0 len buf Mb ->
    exists R1 M1 len1 buf1,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA1.icm_L) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA1.icm_T) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmL v r k R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r + k))
      /\ cmhI s c r hb g0 M0 len1 buf1 M1 /\ frkA Mb M1
      /\ (match buf with
          | Some l => if len <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g0
                      then (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (len + 1), Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.buf_upd l len [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r + k)]))
                      else (len, buf)
          | None => (len, buf)
          end) = (len1, buf1).
  Proof using C FP.
    intros s c r k len buf hb g0 Rb M0 Mb HH0 HC0 RG Hk HL HI.
    destruct HL as (HA & G11 & G14).
    pose proof HA as (HF & G23 & G25 & G19 & G26 & G20 & G29 & G13).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    destruct HI as (HM & HR & HMF & K & Hlr & TB & C512).
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpI4 v RNG FP C ltac:(lia_h17)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia_h17)) as FpIs.
    pose proof (la_sh _ _ _ HM) as (ZS & _ & Zi & _). specialize (Zi ltac:(lia_h17)).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head iset_length is_length w_s] in C92.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    set (gk := gzh_set_comment g0 buf) in HR.
    pose proof (hctxA_setc v RNG hb g0 buf HC0 K) as HCk. fold gk in HCk.
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ccm & Ccmm
                      & _ & _ & _ & _ & _ & _ & Rcmm & _ & _ & _ & _ & _ & _ & _ & Bc).
    unfold gk in Ccm, Ccmm, Rcmm, Bc. cbn [gzh_comment gzh_comm_max gzh_set_comment optrA] in Ccm, Ccmm, Rcmm, Bc.
    pose proof HCk as (HD & _ & _ & _ & _ & _ & Fc & _ & _ & _ & RH & RHs & _ & _ & Oc & _).
    unfold gk in Fc, Oc. cbn [gzh_comment gzh_comm_max gzh_set_comment] in Fc, Oc.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia_h17).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia_h17) Hhal ltac:(lia_h17) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    set (b := arr_get (ic_input c) (ir_next r + k)).
    assert (Hb : 0 <= b < 256) by (apply Rin; lia_h17).
    pose proof (la_in _ _ _ HM (ir_next r + k) ltac:(lia_h17)) as Cy. cbn [w_c] in Cy. fold b in Cy.
    replace (I0 + 1 * (ir_next r + k)) with (I0 + ir_next r + k) in Cy by lia_h17.
    pose proof (icm_pre Mb Rb (I0 + ir_next r + k) k (I0 + ir_next r) S I0 NI) as W1. repeat (feed1 W1).
    destruct W1 as (R1 & MS1 & Fr1).
    assert (HIc : cmhI s c r hb g0 M0 len buf Mb) by exact (conj HM (conj HR (conj HMF (conj K (conj Hlr (conj TB C512)))))).
    destruct buf as [l|].
    -                                       
      destruct Bc as (Bp0 & Bp1 & Bp2 & Bp3 & Bp4 & Bp5 & Bp6 & Bp7 & Bp8 & Bp9).
      cbn [obuf_fitA] in Fc.
      set (p := hba_c hb) in *. set (mx := gzh_comm_max g0) in *.
      destruct (Z_lt_le_dec len mx) as [Lt | Ge].
      +                     
        assert (Hl0 : 0 < zlength l) by lia_h17.
        destruct (Oc Hl0) as (RB & RW).
        pose proof (win_shad_sub RNG p (zlength l) RW ltac:(lia_h17) Hl0) as RBs.
        specialize (Bp9 Hl0).
        assert (WB : forall x : word, p <= bv_unsigned x < p + zlength l -> Mb x <> None) by (intros x Hx; apply Bp7; exact Hx).
        assert (HpB : p + zlength l <= 2 ^ 47) by (clear - Bp4; unfold amem_rng, SHB, HIGHMEM_LO in Bp4; lia_h17).
        assert (WS92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> Mb x <> None)
          by (intros x Hx; apply (la_map_S _ _ _ HM); lia_h17).
        pose proof (icm_bs Mb R1 FA S (I0 + ir_next r + k) b I0 NI) as W. repeat (feed1 W).
        specialize (W H). repeat (feed1 W). specialize (W p len mx). repeat (feed1 W). specialize (W (zlength l)). repeat (feed1 W).
        destruct W as (R2 & MS2 & P22 & Fr2).
        set (Ma := wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 (len + 1))).
        set (M1 := wbytes Ma (zw (p + len)) (Z_to_le_bytes 1 b)).
                                                
        pose proof (lmemA_upd_length v (mkW (iset_length s len) c r) Mb (len + 1) C HM ltac:(cbn [w_r]; lia_h17)) as HMa.
        cbn [wset_s w_s w_c w_r] in HMa. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.iset_length_twice in HMa. fold Ma in HMa.
        pose proof (hrepA6_S v C RNG hb gk Mb (S + 108) (Z_to_le_bytes 4 (len + 1)) HCk HR ltac:(lia_h17)
                      ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17)) as HRa. fold Ma in HRa.
        assert (Hin1 : forall x, p + len <= x < p + len + Z.of_nat (length (Z_to_le_bytes 1 b)) -> hfpA6 H hb gk x).
        { intros x Hx. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. right; right; right. unfold gk.
          cbn [gzh_comment gzh_set_comment obuf_inA]. lia_h17. }
        pose proof (lmemA_hfp v C RNG (mkW (iset_length s (len + 1)) c r) hb gk Ma (p + len) (Z_to_le_bytes 1 b) HMa HCk HRa
                      Hin1 ltac:(intros x Hx; unfold Ma; apply wbytes_grows, WB; rewrite length_Z_to_le_bytes' in Hx;
                                 cbn in Hx; lia_h17)
                      ltac:(lia_h17) ltac:(rewrite length_Z_to_le_bytes'; cbn; lia_h17) ltac:(cbn [w_r]; lia_h17)) as HM1.
        fold M1 in HM1.
        pose proof (hrepA6_stc v RNG hb gk Ma l len b HCk HRa ltac:(unfold gk; reflexivity) ltac:(lia_h17) Hb) as HR1.
        unfold gk in HR1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.gzh_set_comment_twice in HR1. fold p M1 in HR1.
        destruct K as (l0 & E0 & EL0).
        assert (HMF1 : MFRAMEAH v hb g0 (ir_put r) (ir_put r) M0 M1).
        { unfold M1. apply (mfah_wb v hb g0 _ M0 Ma); [| | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17].
          - unfold Ma. apply (mfah_wb v hb g0 _ M0 Mb); [exact HMF | | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17].
            intros x Hx. left. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. lia_h17.
          - intros x Hx. right. rewrite length_Z_to_le_bytes' in Hx. cbn in Hx. right; right; right. rewrite E0.
            cbn [obuf_inA]. unfold zlength in *. lia_h17. }
        assert (FC1 : forall y, in_franges [(S + 108, 4); (p + len, 1)] y -> exists a n, amem_rng a n /\ a <= y < a + n).
        { intros y Hy. cbn [in_franges] in Hy. destruct Hy as [Hy|[Hy|[]]].
          - exists S, 7176. split; [exact AmS | lia_h17].
          - exists p, (zlength l). split; [exact Bp4 | lia_h17]. }
        assert (AG1 : agree_out [(S + 108, 4); (p + len, 1)] Mb M1).
        { unfold M1, Ma. apply agree_out_wbytes; [| lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
          - apply agree_out_wbytes; [apply agree_out_refl | lia_h17 | rewrite length_Z_to_le_bytes'; cbn; lia_h17 |].
            intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17.
          - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia_h17. }
        assert (DBF : forall x, p <= x < p + zlength l -> ~ (FA <= x < sp)).
        { intros x Hx. destruct (HD x ltac:(right; right; right; unfold gk; cbn [gzh_comment gzh_set_comment obuf_inA]; lia_h17))
            as (N1 & _). exact N1. }
        pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
        assert (FK1 : frkA Mb M1).
        { intros o x Ho1 Ho2 Cx.
          eapply (cell_agree_out _ _ Mb M1); [exact AG1 | | lia_h17 | lia_h17 | exact Cx].
          intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]]; [lia_h17|].
          apply (DBF y ltac:(lia_h17)). lia_h17. }
        exists R2, M1, (len + 1), (Some (buf_upd l len [b])).
        split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        split; [cml_close|]. split; [exact P22|].
        split.
        { split; [exact HM1|]. split; [exact HR1|]. split; [exact HMF1|].
          split; [exists l0; split; [exact E0 | rewrite <- EL0; unfold zlength in *;
                                     rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.buf_upd1_eq, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHd3.length_upd1 by lia_h17; reflexivity]|].
          split; [lia_h17|].
          split; [exact (ck_tabs_client Mb M1 _ FC1 AG1 TB)|].
          exact (FK1 512 _ ltac:(lia_h17) ltac:(lia_h17) C512). }
        split; [exact FK1|].
        rewrite (proj2 (Z.ltb_lt len mx) Lt). rewrite wrap32_id by lia_h17. reflexivity.
      +                                   
        pose proof (icm_bm Mb R1 FA S (I0 + ir_next r + k) b I0 NI) as W. repeat (feed1 W).
        specialize (W H). repeat (feed1 W). specialize (W p len mx). repeat (feed1 W).
        destruct W as (R2 & MS2 & P22 & Fr2).
        exists R2, Mb, len, (Some l). split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
        split; [cml_close|]. split; [exact P22|].
        split; [exact HIc|]. split; [apply frkA_refl|].
        rewrite (proj2 (Z.ltb_ge len mx) Ge). reflexivity.
    -                         
      pose proof (icm_bn Mb R1 FA S (I0 + ir_next r + k) b I0 NI) as W. repeat (feed1 W).
      specialize (W H). repeat (feed1 W).
      destruct W as (R2 & MS2 & P22 & Fr2).
      exists R2, Mb, len, None. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
      split; [cml_close|]. split; [exact P22|].
      split; [exact HIc|]. split; [apply frkA_refl | reflexivity].
  Qed.

                                                                    
  Lemma cmh_loop : forall n (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (k x len : Z) (buf : option (list Z)) hb g0
                          (Rb : bvmap 5 word) (M0 Mb : word -> option byte) cp lb ln bf,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= k < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r ->
    (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r - k) <= n)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmL v r k Rb -> cmhI s c r hb g0 M0 len buf Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.loopZ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r - k) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.ss_step (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g0)) (k, x, len, buf)
      = (cp, lb, ln, bf) ->
    exists R1 M1,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA1.icm_L) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA1.icm_X) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzComA3.cmA v r cp R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lb /\ cmhI s c r hb g0 M0 ln bf M1 /\ frkA Mb M1
      /\ k < cp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r /\ 0 <= lb < 256.
  Proof using C FP.
    induction n as [|n IH]; intros s c r k x len buf hb g0 Rb M0 Mb cp lb ln bf HH0 HC RG Hk Hn HL HI Hlp; [lia_h17|].
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI0 & I47 & HNI & _).
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r + k) < 256) by (apply Rin; lia_h17).
    destruct (cmh_A s c r k len buf hb g0 Rb M0 Mb HH0 HC RG Hk HL HI)
      as (R1 & M1 & len1 & buf1 & Hms1 & HL1 & H22 & HI1 & FK1 & Eup).
    pose proof HL1 as (HA1 & T11 & T14).
    pose proof HA1 as (HF1 & T23 & T25 & T19 & T26 & T20 & T29 & T13).
    pose proof HF1 as (K2 & K8 & K9 & K18 & K21 & K27 & K24 & K3 & K4 & K1).
    pose proof (icm_tail RNG M1 R1 (I0 + ir_next r + k) k (ir_have r) (arr_get (ic_input c) (ir_next r + k))) as W3.
    repeat (feed1 W3).
    destruct W3 as (R2 & Hms2 & Q25 & Q19 & Q26 & Q11 & Fr2).
    assert (HA2 : cmA v r (k + 1) R2).
    { unfold cmA, LFIXcp. repeat match goal with |- _ /\ _ => split end;
        first [ (rewrite Q25; f_equal; lia_h17) | (rewrite Q19; reflexivity) | (rewrite Q26; reflexivity)
              | (iaA_keepr; assumption)
              | match goal with |- ?G => idtac "HA2" G end ]. }
    rewrite loopZ_step in Hlp by lia_h17. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdCom2.ss_step at 1 in Hlp. rewrite Eup in Hlp. cbv beta iota in Hlp.
    rewrite (wrap32_id (k + 1)) in Hlp by lia_h17.
    destruct (negb (arr_get (ic_input c) (ir_next r + k) =? 0) && (k + 1 <? ir_have r)) eqn:CT; try rewrite CT in Hms2.
    -                       
      pose proof (Q11 eq_refl) as Q11a.
      apply andb_prop in CT. destruct CT as [_ C2]. apply Z.ltb_lt in C2.
      replace (ir_have r - k - 1) with (ir_have r - (k + 1)) in Hlp by lia_h17.
      assert (HL2 : cmL v r (k + 1) R2).
      { split; [exact HA2|]. split; [rewrite Q11a; f_equal; lia_h17|]. iaA_keepr; exact T14. }
      destruct (IH s c r (k + 1) (arr_get (ic_input c) (ir_next r + k)) len1 buf1 hb g0 R2 M0 M1 cp lb ln bf HH0 HC RG
                  ltac:(lia_h17) ltac:(lia_h17) HL2 HI1 Hlp)
        as (R3 & M3 & Hms3 & HA3 & H33 & HI3 & FK3 & Hcp & Hlb).
      exists R3, M3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HA3|]. split; [exact H33|]. split; [exact HI3|].
      split; [exact (frkA_trans Mb M1 M3 FK1 FK3)|]. split; [lia_h17 | exact Hlb].
    -                      
      injection Hlp as <- <- <- <-.
      exists R2, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HA2|]. split; [iaA_keepr; exact H22|]. split; [exact HI1|]. split; [exact FK1|].
      split; [lia_h17 | exact Hby].
  Qed.
End HL.
End FXG.
