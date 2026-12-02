                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                             
                                                                                                                    
                                                                                                           
                                                                                                              
                                                   
                                                                                                        
                                                                                                                
                                                                                                                     
                                                                                                        
                                                                                                                  
                                                                                                                
                                                                                                                     
                                                                      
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
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC GzHeader InflateHead
  InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHcrcA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzComA4c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdComA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExtA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdExtA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdExtA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzHdA13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Check2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzCom1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExtM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExt3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdExt4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InflMem.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast. Local Ltac feed_one W := match type of W with | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end | ?P -> _ => let H := fresh "Hfeed" in assert (H : P) by first [eassumption | lia | (iaA_keepr; eassumption) | (iaA_keepr; lia)]; specialize (W H); clear H end.
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.
Local Ltac lia_h17 := first [ (hide_disj17; first [ lia | match goal with H : @id Prop (?A \/ ?B) |- _ => change (A \/ B) in H; lia end ]) | lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section HE.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                             
  Lemma cell_stkM : forall (M1 M2 : word -> option byte) a n x,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) M1 M2 -> FA <= a -> a + Z.of_nat n <= FA + 672 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 a n x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 a n x.
  Proof using C.
    intros M1 M2 a n x AG H1 H2 Cx.
    pose proof (ia_lay v C) as (HFA & _ & HFsp & _ & _ & _ & _ & AmF & _).
    pose proof (ia_am v C) as (Am_C & _).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_d_fC v C) as DFC.
    eapply (cell_agree_out _ _ M1 M2); [exact AG | | lia | lia | exact Cx].
    intros y Hy Hin. unfold StackA.stk_out in Hin. cbn [in_franges] in Hin. unfold Callee6a.AM_STK, IA_CSTK in *.
    destruct Hin as [Hin|[Hin|[]]]; [lia|].
    assert (AmC' : amem_rng (CSP - 4096) 4096) by (unfold amem_rng in *; lia).
    exact (no_shadow_inS FA 672 (CSP - 4096) 4096 y AmF AmC' ltac:(lia) ltac:(lia) Hin).
  Qed.

                                                                                                  
  Lemma hext_mc : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (fb : Z) (Rb : bvmap 5 word)
                         (Mb : word -> option byte) hb g l copy,
    H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hctxA v RNG hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 Mb H hb g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s < 2 ^ 32 ->
    0 <= fb < 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 29) 1 fb -> fb = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2 ^ 32 / 256) mod 256 -> Z.land fb 4 <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g = Some l -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_len g - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_max g ->
    copy = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_copy s r -> copy <> 0 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_A) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA1.iex_P) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExtA3.exP v r copy R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 M1 H hb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 232) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hrel g (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g).
  Proof using C FP.
    intros s c r fb Rb Mb hb g l copy HH0 HC HR TB HM HF HV C512 R29 RG Hlr Hfb C25 Efb FB1 Ex Hd0 Ecp Hc.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    clear DZS DZF.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (la_sh _ _ _ HM) as (Zs & Zz & _).
    pose proof (la_sc _ _ _ HM) as Sc.
    pose proof (isl_head _ _ _ _ _ _ _ Sc) as C48. cbn [iset_head is_head w_s] in C48.
    pose proof (isl_length _ _ _ _ _ _ _ Sc) as C92. cbn [iset_head is_length w_s] in C92.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (Hcp : 0 < copy <= ir_have r /\ copy <= is_length s)
      by (rewrite Ecp in Hc |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExtM.ex_copy in *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
                                                            
    pose proof HR as (Hh0 & Hhal & Hh80 & Himg & Ham & Hmap & ZH & _ & _ & _ & _ & Cext & Cxl & Cxm & _ & _ & _ & _ & _ & _
                      & _ & Rxl & Rxm & _ & _ & _ & _ & _ & _ & _ & Bx & _ & _).
    rewrite Ex in Cext, Bx. cbn [optrA] in Cext.
    pose proof Bx as Bx0. cbn [obufA] in Bx0. destruct Bx0 as (Bp0 & Bp1 & Bp2 & Bp3 & Bp4 & Bp5 & Bp6 & Bp7 & Bp8 & Bp9).
    pose proof HC as (HD & Sx & _ & _ & Fx & _ & _ & _ & _ & _ & RH & RHs & Ox & _).
    rewrite Ex in Sx, Fx, Ox. cbn [obuf_fitA obuf_rngA] in Fx, Ox. unfold sep in Sx.
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'.
                                                                                                     
    assert (DFH : H + 80 <= FA \/ FA + 672 <= H).
    { pose proof (hc_apart H 80 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (HD x ltac:(left; lia)))) as X. lia. }
    set (p := hba_x hb) in *. set (xlen := gzh_extra_len g) in *. set (xmax := gzh_extra_max g) in *.
    set (len := is_length s) in *.
    assert (H47 : H + 80 <= 2 ^ 47) by (clear - Ham; unfold amem_rng, SHB, HIGHMEM_LO in Ham; lia).
    assert (RHs' : rng RNG (H / 2 ^ 3 + 2147450880) 10).
    { rewrite (nshz8S H 80 ltac:(lia) Hhal ltac:(lia) ltac:(reflexivity)) in RHs. rewrite ShadowSym.shadow_of_div in RHs.
      exact RHs. }
    assert (Hl0 : 0 < zlength l) by (unfold wrap32 in Hd0; pose proof (Z.land_nonneg (xlen - len) 4294967295); lia).
    destruct (Ox Hl0) as (RB & RW).
    specialize (Bp8 Hl0). specialize (Bp9 Hl0).
    set (d := (xlen - len) mod 2 ^ 32).
    assert (Ed : wrap32 (xlen - len) = d)
      by (unfold wrap32, d; change 4294967295 with (Z.ones 32); apply Z.land_ones; lia).
    rewrite Ed in Hd0.
    assert (Hd : 0 <= d < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    set (n := if xmax <? d + copy then xmax - d else copy).
    assert (En : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_n s copy g = n).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_n. fold len xlen xmax. rewrite Ed. rewrite (wrap32_id (d + copy)) by lia. reflexivity. }
    assert (Hn : 0 < n <= copy /\ d + n <= xmax) by (unfold n; destruct (Z.ltb_spec xmax (d + copy)); lia).
                                                                                              
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
    pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (W232 : forall y : word, FA + 232 <= bv_unsigned y < FA + 240 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    assert (W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
    pose proof (iexh_mc Mb Rb FA S ZP fb) as W. iaA_feedq W; iaA_feed W. specialize (W H). iaA_feedq W; iaA_feed W.
    specialize (W (ir_have r) len copy (ir_bits r) p xlen xmax (I0 + ir_next r) d n). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). do 4 (try feed_one W). iaA_feed W.
    destruct W as (R1 & MS1 & B1 & B10 & B11 & B12 & B19 & B26 & B20 & B22 & Fr1).
    set (M1 := wbytes (wbytes Mb (zw (FA + 232)) (Z_to_le_bytes 8 (ir_have r)))
                      (zw (FA + 320)) (Z_to_le_bytes 8 (ir_bits r))) in MS1.
    pose proof (lmemA_tmp v C (mkW s c r) Mb 232 (ir_have r) HM ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r]; lia)) as HM1a.
    pose proof (lmemA_tmp v C (mkW s c r) _ 320 (ir_bits r) HM1a ltac:(lia) ltac:(lia)
                  ltac:(cbn [w_r]; lia)) as HM1. fold M1 in HM1.
    assert (AG1 : agree_out [(FA + 232, 8); (FA + 320, 8)] Mb M1).
    { unfold M1. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia.
      - intros y Hy. rewrite length_Z_to_le_bytes' in Hy. cbn [in_franges]. cbn in Hy. lia. }
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) Mb M1).
    { unfold M1. apply (mfa0_F v C); [| lia | rewrite length_Z_to_le_bytes'; cbn; lia].
      apply (mfa0_F v C); [apply mfa0_refl | lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    pose proof (hrepA6_mframeA v C RNG hb g (ir_put r) (ir_put r) Mb M1 HC HR ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF1)) as HR1.
    pose proof (hrepA6_obufs M1 H hb g HR1) as (Bx1 & _ & _). rewrite Ex in Bx1.
    pose proof Bx1 as Bx10. cbn [obufA] in Bx10. destruct Bx10 as (_ & _ & _ & _ & _ & _ & _ & Bq7 & Bq8 & Bq9).
    specialize (Bq8 Hl0). specialize (Bq9 Hl0).
    assert (TB1 : ck_tabs_shz0 M1).
    { apply (ck_tabs_client Mb M1 [(FA + 232, 8); (FA + 320, 8)]); [| exact AG1 | exact TB].
      intros y Hy. exists FA, 672. cbn [in_franges] in Hy. split; [exact AmF | lia]. }
                                                      
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn' & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    assert (Hm8 : CSP mod 8 = 0) by (Z.div_mod_to_equations; first [solve [clear - CC3 H H0 H50 HH0 Hc Hcp Hh0 copy len q q9 r r0 r10 v; lia] | lia]).
    assert (H16 : 16384 <= CSP) by (unfold IA_CSTK, HIGHMEM_LO in *; lia).
    pose proof (la_sh _ _ _ HM1) as (_ & _ & Zi1 & _ & _ & _ & _ & _ & _ & Stk1). specialize (Zi1 ltac:(lia)).
    pose proof (la_awin _ _ _ HM1) as (_ & AWI & _). specialize (AWI ltac:(lia)).
    set (bs := InflMem.cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat n)).
    assert (Hlen : length bs = Z.to_nat n) by (apply InflMem.cbytes_length).
    assert (HnL : Z.of_nat (length bs) = n) by (rewrite Hlen; first [solve [clear - H16 HFA HH0 HS HZ Hc Hcp Hh0 Hlen Hn Rbt bs copy d g hb len n r s v xlen xmax; lia] | lia]).
    assert (Hrdn : rdn s6a_segs M1 (zw (I0 + ir_next r)) (length bs) = Some bs).
    { rewrite Hlen. apply (InflMem.cells_rdn_bytes s6a_segs M1 I0 NI _ (ir_next r) (Z.to_nat n) (la_in _ _ _ HM1)); first [solve [clear - H16 HFA HH0 HI0 HS HZ Hc Hcp Hh0 Hlen Hn I47 Rbt Rn Rnh bs copy d g hb len n r s v xlen xmax; lia] | lia]. }
    pose proof (ia_d_sI v C) as DIC.
    assert (DPS : I0 + ir_next r + n <= CSP - 4096 \/ CSP <= I0 + ir_next r).
    { destruct (Z_le_gt_dec (I0 + ir_next r + n) (CSP - 4096)) as [L|L]; [left; exact L | right].
      destruct (Z_le_gt_dec CSP (I0 + ir_next r)) as [L'|L']; [exact L'|exfalso].
      destruct (DIC (Z.max (I0 + ir_next r) (CSP - 4096)) ltac:(unfold IA_CSTK; first [solve [clear - H16 HFA HH0 HS HZ Hc Hcp Hh0 Hlen Hn L Rbt Rn Rnh bs copy d g hb len n r s v xlen xmax; lia] | lia])) as (N1 & _). unfold IA_CSTK in N1. first [solve [clear - H16 HFA HH0 HS HZ Hc Hcp Hh0 Hlen Hn L' N1 Rbt bs copy d g hb len n r s v xlen xmax; lia] | lia]. }
                                                            
    assert (BI : p + d + n <= I0 \/ I0 + NI <= p + d).
    { exact (hc_apart (p + d) n I0 (I0 + NI) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - HNI v; lia] | lia])
               (fun x Hx => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (HD x ltac:(right; left; cbn [obuf_inA]; rewrite Ex;
                                                                                 cbn [obuf_inA]; unfold zlength in *; first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Hx Rbt bs copy d g hb l len n p r s v x xlen xmax; lia] | lia]))))))))). }
    assert (BCS : p + zlength l <= CS).
    { destruct (HD (p + zlength l - 1) ltac:(right; left; rewrite Ex; cbn [obuf_inA]; first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hl0 Hlen Hn Rbt bs copy d g hb l len n p r s v xlen xmax; lia] | lia]))
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). first [solve [clear - HH0 Hc Hcp Hh0 L copy l len p r v; lia] | lia]. }
    destruct (AsanCalleeFk6a.asan_memcpy_run6aFk_ok RNG M1 R1 (p + d) (I0 + ir_next r) (Z.to_nat n) bs (zw iexh_RM) CSP
                ltac:(rewrite <- Hlen; exact Hrdn) ltac:(first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia]) ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; first [solve [clear - Bp1 CC2 Fx H47 HH0 HNI Hc Hcp Hd0 Hh0 Hn I47 Rn Rnh S47 copy d l len n p r v xmax; lia] | lia]) ltac:(first [solve [clear - Bp3 H16 HH0 HI0 Hc Hcp Hd Hh0 Himg Hn Rn copy d len n p r v xmax; lia] | lia])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; first [solve [clear - CC2 Fx H47 HH0 Hc Hcp Hd0 Hh0 Hn I47 Rnh S47 copy d l len n r v xmax; lia] | lia]) ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; first [solve [clear - BI HH0 Hc Hcp Hh0 Hn Rn Rnh copy d len n p r v xmax; lia] | lia])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; intros y Hy; apply Bq7; first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Hy Rbt bs copy d g hb l len n p r s v xlen xmax y; lia] | lia])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; intros _;
                      split; [exact (IbStk6a.shz_sub M1 I0 NI (I0 + ir_next r) n ltac:(first [solve [clear - HI0 v; lia] | lia]) ltac:(first [solve [clear - Rn r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn Rnh copy d len n r v xmax; lia] | lia])
                                                     ltac:(first [solve [clear - I47 v; lia] | lia]) Zi1)|];
                      split; [exact (IbStk6a.shz_sub M1 p (zlength l) (p + d) n ltac:(first [solve [clear - Bp0 HH0 Hc Hcp Hh0 copy len p r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - Fx HH0 Hc Hcp Hh0 Hn copy d l len n p r v xmax; lia] | lia])
                                                     ltac:(unfold IA_CSTK in *; first [solve [clear - BCS CC2 HH0 Hc Hcp Hh0 I47 Rnh copy l len p r v; lia] | lia]) Bq9)|];
                      split; [exact (IbStk6a.asan_win_sub M1 I0 NI (I0 + ir_next r) n ltac:(first [solve [clear - Rn r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn Rnh copy d len n r v xmax; lia] | lia]) AWI)|];
                      exact (IbStk6a.asan_win_sub M1 p (zlength l) (p + d) n ltac:(first [solve [clear - HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - Fx HH0 Hc Hcp Hh0 Hn copy d l len n p r v xmax; lia] | lia]) Bq8))
                (la_rt _ _ _ HM1) (la_inv _ _ _ HM1)
                ltac:(unfold Callee6a.AM_STK, IA_CSTK, HIGHMEM_LO in *; first [solve [clear - CHi HH0 Hc Hcp Hh0 copy len r v; lia] | lia]) ltac:(first [solve [clear - CC2 HH0 Hc Hcp Hh0 copy len r v; lia] | lia])
                ltac:(unfold Callee6a.AM_STK; exact (proj2 (stkk_split M1 CSP 512 Hm8 H16 ltac:(lia) Stk1)))
                ltac:(intros y Hy; apply (la_map_cs _ _ _ HM1); unfold Callee6a.AM_STK, IA_CSTK in *; first [solve [clear - HH0 Hc Hcp Hh0 Hy copy len r v y; lia] | lia])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; unfold Callee6a.AM_STK, IA_CSTK in *; first [solve [clear - BCS BI DPS Fx HH0 Hc Hcp Hd0 Hh0 Hn Rh Rn Rnh copy d l len n p r v xmax; lia] | lia])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; unfold Callee6a.AM_STK; exact DPS)
                ltac:(apply ret_ok_even; reflexivity)
                ltac:(change (reg_get R1 1) with (getr R1 1); exact B1)
                ltac:(change (reg_get R1 2) with (getr R1 2); iaA_keepr; exact F2)
                ltac:(change (reg_get R1 10) with (getr R1 10); exact B10)
                ltac:(change (reg_get R1 11) with (getr R1 11); exact B11)
                ltac:(change (reg_get R1 12) with (getr R1 12); rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; exact B12)
                Rimg
                ltac:(eapply rng_sub; [exact Rcs | unfold Callee6a.AM_STK, IA_CSTK in *; first [solve [clear - v; lia] | lia]
                                      | unfold Callee6a.AM_STK, IA_CSTK in *; first [solve [clear - v; lia] | lia]])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; eapply rng_sub; [exact (ia_fpI v RNG FP C) | first [solve [clear - Rn r v; lia] | lia] | first [solve [clear - HH0 Hc Hcp Hh0 Hn Rnh copy d len n r v xmax; lia] | lia]])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; eapply rng_sub; [exact RB | first [solve [clear - HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Fx HH0 Hc Hcp Hh0 Hn copy d l len n p r v xmax; lia] | lia]])
                ltac:(rewrite Z2Nat.id by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]; intros _;
                      split; [exact (fa_wsh_in v RNG FP (I0 + ir_next r) n ltac:(first [solve [clear - Rn r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn Rnh copy d len n r v xmax; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]))|];
                      exact (A_uwbodyF.win_shad_rng_sub RNG p (zlength l) (p + d) n RW ltac:(first [solve [clear - Bp0 HH0 Hc Hcp Hh0 copy len p r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia]) ltac:(first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia])
                                                         ltac:(first [solve [clear - Fx HH0 Hc Hcp Hh0 Hn copy d l len n p r v xmax; lia] | lia]))))
      as (R2 & M2 & MS2 & A10 & A2 & Fr2 & AG2 & STK2 & GR2 & INV2).
    set (Mw := wbytes M1 (zw (p + d)) bs) in AG2.
                                                                  
    assert (Hbs : bZ bs = arr_slice (ic_input c) (ir_next r) n).
    { unfold bs. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Check2.bZ_cbytes (ic_input c) (ir_next r) (Z.to_nat n)) as K.
      rewrite Z2Nat.id in K by first [solve [clear - HH0 Hc Hcp Hh0 Hn copy d len n r v xmax; lia] | lia]. exact (K ltac:(intros i Hi; apply Rin; first [solve [clear - HH0 Hc Hcp Hh0 Hi Hn Rn Rnh copy d i len n r v xmax; lia] | lia])). }
    set (g' := gzh_set_extra g (Some (buf_upd l d (bZ bs)))).
    assert (Eg : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExtM.ex_g s c r copy g = g').
    { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_g_call s c r copy g l Ex ltac:(fold xlen xmax len; rewrite Ed; first [solve [clear - Hd0 d xmax; lia] | lia])).
      fold xlen len. rewrite Ed, En, <- Hbs. reflexivity. }
    rewrite Eg.
    assert (Lup : length (buf_upd l d (bZ bs)) = length l)
      by (unfold buf_upd; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdExt3.exh_upd_len; unfold bZ; rewrite length_map; unfold zlength in *; first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Rbt bs copy d g hb l len n r s v xlen xmax; lia] | lia]).
    pose proof (hctxA_setx v RNG hb g l (buf_upd l d (bZ bs)) Ex Lup HC) as HC'. fold g' in HC'.
    pose proof (hrepA6_memcpy v RNG hb g M1 l d bs HC HR1 Ex ltac:(first [solve [clear - HH0 Hc Hcp Hd Hh0 copy d len r v; lia] | lia]) ltac:(first [solve [clear - Fx HH0 Hc Hcp Hh0 Hn HnL bs copy d l len n r v xmax; lia] | lia])) as HRw. fold p Mw g' in HRw.
    assert (HMw : LMEMA v (mkW s c r) Mw).
    { apply (lmemA_hfp v C RNG (mkW s c r) hb g M1 (p + d) bs HM1 HC HR1); [| | first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Bp1 CC2 Fx H47 HH0 Hc Hcp Hd0 Hh0 Hn HnL I47 Rn Rnh S47 bs copy d l len n p r v xmax; lia] | lia] | cbn [w_r]; first [solve [clear - Rput r v; lia] | lia]].
      - intros x Hx. right; left. rewrite Ex. cbn [obuf_inA]. unfold zlength in *. first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Hx Lup Rbt bs copy d g hb l len n p r s v x xlen xmax; lia] | lia].
      - intros x Hx. apply Bq7. first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Hx Lup Rbt bs copy d g hb l len n p r s v x xlen xmax; lia] | lia]. }
    assert (GRw : forall x : word, Mw x <> None -> M2 x <> None).
    { intros x Hx. destruct (in_franges_dec (StackA.stk_out CSP Callee6a.AM_STK) (bv_unsigned x)) as [Hin | Hout].
      - apply GR2. destruct (Z_lt_le_dec (bv_unsigned x) (p + d)) as [Lx|Lx];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (p + d + n)) as [Ux|Ux]].
        + unfold Mw in Hx. rewrite wbytes_inside in Hx; [exact Hx | first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Bp1 CC2 Fx H47 HH0 Hc Hcp Hd0 Hh0 Hn HnL I47 Rn Rnh S47 bs copy d l len n p r v xmax; lia] | lia] | first [solve [clear - HH0 Hc Hcp Hh0 Lx bs copy d len p r v x; lia] | lia]].
        + apply Bq7. first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Lup Lx Rbt Ux bs copy d g hb l len n p r s v x xlen xmax; lia] | lia].
        + unfold Mw in Hx. rewrite wbytes_inside in Hx; [exact Hx | first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Bp1 CC2 Fx H47 HH0 HNI Hc Hcp Hd0 Hh0 Hn HnL I47 Rn Rnh S47 bs copy d l len n p r v xmax; lia] | lia] | first [solve [clear - HH0 Hc Hcp Hh0 HnL Ux bs copy d len n p r v x; lia] | lia]].
      - rewrite (AG2 x Hout). exact Hx. }
    assert (HM2 : LMEMA v (mkW s c r) M2)
      by (apply (lmemA_stk v (mkW s c r) Mw M2 512 C HMw ltac:(lia) AG2 GRw INV2 STK2); cbn [w_r]; lia).
    assert (MF2 : MFRAMEA0 v (ir_put r) (ir_put r) Mw M2)
      by (apply (mfa0_stk v C _ Mw Mw M2 512); [apply mfa0_refl | lia | exact AG2 | exact GRw]).
    pose proof (hrepA6_mframeA v C RNG hb g' (ir_put r) (ir_put r) Mw M2 HC' HRw ltac:(lia) ltac:(lia)
                  (MFRAMEA_of0 v _ _ _ _ MF2)) as HR2.
                                                   
    assert (AGw : agree_out [(p + d, n)] M1 Mw).
    { unfold Mw. apply agree_out_wbytes; [apply agree_out_refl | first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Bp1 CC2 Fx H47 HH0 Hc Hcp Hd0 Hh0 Hn HnL I47 Rn Rnh S47 bs copy d l len n p r v xmax; lia] | lia] |]. intros y Hy. cbn [in_franges]. first [solve [clear - HH0 Hc Hcp Hh0 HnL Hy bs copy d len n p r v y; lia] | lia]. }
    assert (DFb : forall a k, FA <= a -> a + k <= FA + 672 -> disj_franges [(p + d, n)] a k).
    { intros a k Ka1 Ka2 y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct (HD y ltac:(right; left; rewrite Ex; cbn [obuf_inA]; unfold zlength in *; first [solve [clear - DFH Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hd0 Hh0 Hin Hl0 Hlen Hn Hy Ka1 Ka2 Lup Rbt Sx a bs copy d g hb k l len n p r s v xlen xmax y; lia] | lia])) as (N1 & _).
      apply N1. first [solve [clear - DFH Fa1 Fx HH0 Hc Hcp Hd Hh0 Hin Hn Hy Ka1 Ka2 N1 Sx a copy d k l len n p r v xmax y; lia] | lia]. }
    assert (Ccell : forall a k x, FA <= a -> a + Z.of_nat k <= FA + 672 -> cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ka1 Ka2 Cx. apply (cell_stkM Mw M2 a k x AG2); [lia | lia |].
      eapply (cell_agree_out _ _ M1 Mw); [exact AGw | apply DFb; lia | lia | lia | exact Cx]. }
    assert (C232w : cell s6a_segs M1 (FA + 232) 8 (ir_have r)).
    { unfold M1. apply cell_write_other; [apply cell_write_same | ..];
        first [lia | (rewrite length_Z_to_le_bytes'; cbn; lia) | cbn; lia]. }
    assert (C320w : cell s6a_segs M1 (FA + 320) 8 (ir_bits r))
      by (unfold M1; apply cell_write_same; [lia | cbn; lia]).
    assert (C512w : cell s6a_segs M1 (FA + 512) 8 ((S + 108) / 2 ^ 3)).
    { eapply (cell_agree_out _ _ Mb M1); [exact AG1 | | lia | lia | exact C512].
      intros y Hy Hin. cbn [in_franges] in Hin. lia. }
    pose proof (Ccell (FA + 232) 8%nat _ ltac:(lia) ltac:(cbn; lia) C232w) as D232.
    pose proof (Ccell (FA + 320) 8%nat _ ltac:(lia) ltac:(cbn; lia) C320w) as D320.
    pose proof (Ccell (FA + 512) 8%nat _ ltac:(lia) ltac:(cbn; lia) C512w) as D512.
                                                                          
    pose proof (ia_fs v _ M2 408 _ HM2 ltac:(unfold ia_fslots; ia_inl)) as D408.
    pose proof (ia_FK v C) as CFK.
    try (change (reg_get R2 2) with (getr R2 2) in A2).
    assert (Ht4 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 64)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (iexh_mret M2 R2 FA S ZP fb ltac:(iaA_keepr; exact F9) ltac:(lia) Hfb RNG FpF H ((S + 56) / 2 ^ 3) FK)
      as W.
    iaA_feedq W; iaA_feed W.
    lazymatch type of W with ex _ => idtac | ?T => idtac "MRET-LEFT" T end.
    destruct W as (R3 & MS3 & E1 & E29 & Fr3).
    exists R3, M2. split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS3]|].
    split.
    { unfold exP, LFIXcp. repeat match goal with |- _ /\ _ => split end;
        first [ assumption | (iaA_keepr; assumption) | (iaA_keepr; rewrite A2; reflexivity)
              | match goal with |- ?G => idtac "XPM" G end ]. }
    split; [exact HM2|]. split; [exact HR2|].
    split.
    { apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ Mb Mw M2); [| exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF2))
                                                          | intros x Hx; exact Hx].
      apply (MFRAMEAH_trans v hb g g _ (ir_put r) _ Mb M1 Mw);
        [exact (MFRAMEAH_of v hb g _ _ _ _ (MFRAMEA_of0 v _ _ _ _ MF1)) | | intros x Hx; exact Hx].
      unfold Mw. apply (mfah_wb v hb g _ M1 M1); [exact (MFRAMEAH_of v hb g _ _ _ _ (mfA_refl v _ M1)) | | first [solve [clear - Bp3 HH0 Hc Hcp Hd Hh0 copy d len p r v; lia] | lia] | first [solve [clear - Bp1 CC2 Fx H47 HH0 Hc Hcp Hd0 Hh0 Hn HnL I47 Rn Rnh S47 bs copy d l len n p r v xmax; lia] | lia]].
      intros x Hx. right. right; left. rewrite Ex. cbn [obuf_inA]. unfold zlength in *. first [solve [clear - Fx H16 HFA HH0 HS HZ Hc Hcp Hd Hh0 Hlen Hn Hx Lup Rbt bs copy d g hb l len n p r s v x xlen xmax; lia] | lia]. }
    split.
    { assert (TBw : ck_tabs_shz0 Mw).
      { apply (ck_tabs_client M1 Mw [(p + d, n)]); [| exact AGw | exact TB1].
        intros y Hy. exists p, (zlength l). cbn [in_franges] in Hy. split; [exact Bp4 | lia]. }
      apply (InflGzHdA13.ck_tabs_agreeA v C Mw M2 (StackA.stk_out CSP Callee6a.AM_STK)); [| exact AG2 | exact TBw].
      intros y Hy. right; right; right; right. exact (stkk_out_sub CSP 512 y Hm8 H16 ltac:(lia) Hy). }
    split; [exact D232|]. split; [exact D320|]. split; [exact D512|].
                                     
    unfold g', ZiHdKept.hrel. clear - Ex Lup. destruct g as [gt gtm gxf gos gx gxl gxm gn gnm gc gcm gh gd].
    cbn [gzh_extra gzh_set_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max] in *. subst gx.
    split; [exists l; split; [reflexivity | left; exact Lup]|].
    split; [apply ZiHdKept.bk_refl|]. split; [apply ZiHdKept.bk_refl|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End HE.
End FXG.
