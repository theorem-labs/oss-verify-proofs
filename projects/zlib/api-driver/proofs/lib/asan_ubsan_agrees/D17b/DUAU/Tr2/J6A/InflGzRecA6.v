                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                             
                                                                                                                    
                                                                           
                                
                                                                                  
                                                                                               
                                                                                                                   
                                             
                                                                                           
                                                                                                        
                                                                                                                 
                                                                                                       
                                                                                                              
                                                                                           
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExlM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzOsM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHd2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdLoop. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflHdOs2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzOsA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzFlA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdLoopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdHcrcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdChainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzRecW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma dispatch_h_OS' : forall flush s c r g H, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.dispatch_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflatePHead.whd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) H, g) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_OS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g).
Proof.
  intros flush s c r g H Hm. unfold dispatch_h, hbind, hgs. unfold whd. cbn [fst w_s].
  replace (is_mode (iset_head s H)) with OS by (destruct s; cbn in *; symmetry; exact Hm).
  reflexivity.
Qed.

Section R2.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                         
  Lemma recinv_rec2 : forall hb g0 g g' M (o1 o2 : Z) (b1 b2 : list byte) p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g M ->
    0 <= o1 -> o1 + Z.of_nat (length b1) <= 80 -> 0 <= o2 -> o2 + Z.of_nat (length b2) <= 80 -> 0 <= p <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hrepA6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o1)) b1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o2)) b2) H hb g' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra_max g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name_max g -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comm_max g ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o1)) b1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (H + o2)) b2).
  Proof using C.
    intros hb g0 g g' M o1 o2 b1 b2 p (HC0 & HK & HR & HCL & En & Ec & Ex) Ho1 Hb1 Ho2 Hb2 Hp HR' E1 E2 E3 E4 E5 E6.
    pose proof HR as (Hh0 & _ & Hh80 & _).
    assert (HK' : ZiHdKept.hrel g0 g')
      by exact (ZiHdKept.hrel_trans g0 g g' HK (ZiHdKept.hrel_set_scalar g g' E1 E2 E3 E4 E5 E6)).
    split; [exact HC0|]. split; [exact HK'|]. split; [exact HR'|].
    split; [| split; [rewrite E2; exact En|]; split; [rewrite E3; exact Ec | rewrite E1; exact Ex]].
    refine (CLRSA_step v C RNG hb g0 g g' M _ p p HC0 HK HR ltac:(lia) ltac:(lia)
              (mfah_rec v hb g p M _ o2 b2
                 (mfah_rec v hb g p M M o1 b1 ltac:(apply MFRAMEAH_of; apply MFRAMEA_refl) Ho1 Hb1 ltac:(lia) ltac:(lia))
                 Ho2 Hb2 ltac:(lia) ltac:(lia)) HCL
              (CLRSA_noclr hb g g' _ _) _ _ _).
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdS.NOCLR. rewrite E1, E2, E3. split; [|split]; intros N; exact N.
    - intros N1 N2. rewrite E1 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E2 in N2. exfalso. exact (N1 N2).
    - intros N1 N2. rewrite E3 in N2. exfalso. exact (N1 N2).
  Qed.
End R2.

Section P20.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).
  Local Abbreviation H := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v).

                                                                                                      
  Lemma os_crcG : forall s c r1 (R2 : bvmap 5 word) (Mx : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) Mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mx (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXcp v R2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) ->
    exists R3 Mx',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_C) Mx OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_F) Mx' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mx' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) c r1) Mx'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mx' (FA + 512) 8 (Z.shiftr (S + 108) 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R3 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880)
      /\ (forall p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v p p Mx Mx').
  Proof using C FP.
    intros s c r1 R2 Mw Tw HMw C512w HX RG Hck HF G25 G23 G29'.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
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
      by first [ solve [ clear - Rbt Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb1 Rhold1; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia) ].
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    assert (Hw : 0 <= is_wrap s < 8) by first [ solve [ clear - X1; lia ] | lia ].
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
    { pose proof AmS as AmS2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
                                                    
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
    { unfold fb. rewrite fb_512. rewrite land_mod32 by first [ (split; [vm_compute; discriminate | vm_compute; reflexivity]) | reflexivity | lia ]. reflexivity. }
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
                             
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Eos : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (ir_hold r1) = iset_check s c1)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1, hcrc_on;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Eos.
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
      specialize (W NF (ir_hold r1) ((S + 56) / 2 ^ 3) (is_check s)). iaA_feed W.
      lazymatch type of W with ex _ => idtac | ?T => idtac "OSHCON-LEFT" T end.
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
      lazymatch type of W with ex _ => idtac | ?T => idtac "OSHCRET-LEFT" T end.
      destruct W as (R5 & MS5 & B1 & B15 & B13 & B29 & FR5).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1) as HM4. cbn [wset_s w_s] in HM4.
      exists R5, (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)).
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))|].
      split; [exact (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                       ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia))|].
      split; [exact HM4|].
      split.
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 512 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C512w | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact G25|]. split; [exact B13|]. split; [exact B29|].
      split; [iaA_keepr; exact K19|].
      intros p.
      eapply MFRAMEA_trans;
        [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| exact (MF3 p)]. unfold M2.
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
    all: assert (Eos : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (ir_hold r1) = s)
           by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1, hcrc_on;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Eos.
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
    all: exists R3, Mw.
    all: split; [exact MS3|]. all: split; [exact Tw|]. all: split; [exact HMw|]. all: split; [exact C512w|].
    all: split; [unfold LFIXA; iaA_keepr; repeat split; assumption|].
    all: split; [iaA_keepr; exact G25|]. all: split; [exact A13|]. all: split; [iaA_keepr; exact G29'|].
    all: split; [exact A19|].
    all: intros p; apply MFRAMEA_refl.
  Qed.

  Section X.
    Hypothesis XCh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA2.harm_EXTRA_coreAT.

                                                                                                        
    Lemma os_modeX_h : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) hb g0 g s1 c r1 Rb Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g Mb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 28) / 2 ^ 3 + 2147450880) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->                                    
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) H) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0), g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s1 c r1 Rb Mb T HH0 Hm RI HM C512 HX HF RG G25 G13 G29 G19 PIe SB0 MF0 N4.
      pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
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
        by (apply land_mod32; [first [ (split; [vm_compute; discriminate | vm_compute; reflexivity]) | lia ] | reflexivity]).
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
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) Mb M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g Mb M1 (ir_put r1) RI Hput1 MFw) as RI1.
      pose proof (mfah_step v hb g0 _ _ M0 Mb M1 MF0 MFw) as MF1.
      assert (HX1 : LXA v (mkW (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0)))
        by exact (LXA_osX v s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      assert (SB1 : same_blocksA (w_s w0) (iset_mode s1 EXLEN)).
      { eapply sbA_trans; [exact SB0 |]. unfold same_blocksA. cbn [iset_mode is_self_blk is_window_blk is_wbits].
        repeat split; reflexivity. }
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      destruct (Z.eq_dec (Z.land (is_flags s1) 1024) 0) as [Hf|Hf].
      - assert (Hf' : Z.land (is_flags s1 mod 2 ^ 32) 1024 = 0) by (rewrite L1024; exact Hf).
        pose proof (ios_mode_n Mb Rb FA S (is_flags s1 mod 2 ^ 32)) as W. iaA_feed W.
        lazymatch type of W with ex _ => idtac | ?T => idtac "MODEN-LEFT" T end.
        destruct W as (R2 & MS2 & B23 & B5 & B12 & FR2).
        fold M1 in MS2.
        destruct (exl_fromN_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) R2 M1
                    T1 HH0 eq_refl RI1 HM2 C512_1 HX1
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
        lazymatch type of W with ex _ => idtac | ?T => idtac "MODEP-LEFT" T end.
        destruct W as (R2 & MS2 & B23 & B5 & B12 & FR2).
        fold M1 in MS2.
        destruct (exl_fromP_h v C RNG FP XCh w0 M0 hb g0 g (iset_mode s1 EXLEN) c (irset_bits (irset_hold r1 0) 0) R2 M1
                    T1 HH0 eq_refl RI1 HM2 C512_1 HX1
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    ltac:(cbn [ir_have irset_bits irset_hold]; iaA_keepr; exact G25)
                    ltac:(cbn [ir_hold irset_bits irset_hold]; exact B23)
                    ltac:(cbn [ir_bits irset_bits irset_hold]; exact B5)
                    ltac:(iaA_keepr; exact G29)
                    ltac:(cbn [is_flags iset_mode]; exact B12)
                    PIe ltac:(cbn [is_flags iset_mode]; exact Hf) ltac:(cbn [ir_bits irset_bits]; lia) SB1
                    ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) ltac:(cbn [ir_next irset_bits irset_hold]; lia))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.

                                                                                                             
                                                     
    Lemma os_tailG_h : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) hb g0 g s c r1 n0 R1 Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g Mb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA2.ose v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->                                    
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA1.ios_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN) H) c
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0),
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_os (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_set_xflags g (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 255)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 8))))
             R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r1 n0 R1 Mb T HH0 Hm RI HM C512 HX HH PIe Hck SB0 MF0 N4.
      pose proof HH as (HF & G10 & G25 & G23 & G29 & RG & B16).
      cbn [w_r] in G10, G25, G23, B16.
      pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
      assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
        by first [ solve [ clear - Rbt Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | solve [ clear - Rb1 Rhold1; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia ] | (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia) ].
      assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
      assert (Hxn : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
      assert (Hhv : 0 <= ir_have r1 < 2 ^ 64) by lia.
      assert (G29' : getr R1 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact G29).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
      pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
      pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
      pose proof (ia_fs v _ _ 400 _ HM ltac:(unfold ia_fslots; ia_inl)) as C400.
      assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None)
        by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
      destruct (rec_facts v C RNG hb g0 g Mb _ RI HM)
        as (C48 & Hhd & Hhda & AmH & ZH & WH & DSH & DFH & DNH & FpH & FpHs & Himg & HCg).
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
                                                                                      
      pose proof (ios_t1 Mb R1 FA S H (ir_hold r1) (I0 + ir_next r1)) as W. iaA_feed W.
      try (specialize (W (ir_have r1)); iaA_feed W).
      lazymatch type of W with ex _ => idtac | ?T => idtac "OST1-LEFT" T end.
      destruct W as (R2 & MS2 & FR2).
      set (xf := Z.land (ir_hold r1) 255). set (os := swrap32 (Z.shiftr (ir_hold r1) 8)).
      assert (Exf : Z_to_le_bytes 4 (ir_hold r1 mod 2 ^ 8) = Z_to_le_bytes 4 xf).
      { unfold xf. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
      assert (Eos : Z_to_le_bytes 4 (ir_hold r1 / 2 ^ 8) = Z_to_le_bytes 4 os).
      { unfold os. rewrite InflGzFlA4.bytes4_swrap32, Z.shiftr_div_pow2 by lia. reflexivity. }
      rewrite Exf, Eos in MS2.
      assert (Hxf : - 2 ^ 31 <= xf < 2 ^ 31).
      { unfold xf. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 8) ltac:(lia)). lia. }
      pose proof (swrap32_range (Z.shiftr (ir_hold r1) 8)) as Hos. fold os in Hos.
                                                          
      pose proof (lmemA_next v (mkW s c (irset_next r1 n0)) r1 Mb C HM eq_refl eq_refl eq_refl eq_refl
                    ltac:(cbn [w_r ir_put irset_next]; lia)) as HMw.
      cbn [wset_r] in HMw.
      set (Mw := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in HMw, MS2.
      assert (MFw : MFRAMEA v (ir_put r1) (ir_put r1) Mb Mw)
        by (unfold Mw; apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]).
      pose proof (recinv_mf v C RNG hb g0 g Mb Mw (ir_put r1) RI Hput1 MFw) as RIw.
      pose proof RIw as (_ & _ & HRw & _).
      assert (Tw : ck_tabs_shz0 Mw)
        by (unfold Mw; apply (ck_tabs_w v C); [exact T | lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]).
      assert (C512w : cell s6a_segs Mw (FA + 512) 8 (Z.shiftr (S + 108) 3))
        by (unfold Mw; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (WHw : forall y : word, H <= bv_unsigned y < H + 80 -> Mw y <> None)
        by (intros y Hy; unfold Mw; apply wbytes_grows, WH; lia).
      pose proof (hrepA6_xfos v RNG hb g Mw xf os HCg HRw Hxf Hos) as HR2.
      pose proof (recinv_rec2 v C RNG hb g0 g (gzh_set_os (gzh_set_xflags g xf) os) Mw 16 20
                    (Z_to_le_bytes 4 xf) (Z_to_le_bytes 4 os) (ir_put r1) RIw ltac:(lia) ltac:(cbn; lia) ltac:(lia)
                    ltac:(cbn; lia) Hput1 HR2
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)
                    ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity) ltac:(destruct g; reflexivity)) as RI2.
      assert (Hput1w : 0 <= ir_put (w_r (mkW s c r1)) <= NO) by (cbn [w_r]; exact Hput1).
      pose proof (lmemA_hrec v C RNG (mkW s c r1) hb g Mw 16 (Z_to_le_bytes 4 xf) HMw HCg Himg AmH WHw
                    ltac:(lia) ltac:(cbn; lia) Hput1w) as HM1.
      set (M1 := wbytes Mw (zw (H + 16)) (Z_to_le_bytes 4 xf)) in HM1, MS2, RI2.
      pose proof (lmemA_hrec v C RNG (mkW s c r1) hb g M1 20 (Z_to_le_bytes 4 os) HM1 HCg Himg AmH
                    ltac:(intros y Hy; unfold M1; apply wbytes_grows, WHw; lia) ltac:(lia) ltac:(cbn; lia) Hput1w) as HM2.
      set (M2 := wbytes M1 (zw (H + 20)) (Z_to_le_bytes 4 os)) in HM2, MS2, RI2.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2. apply (ck_tabs_rec M1 (H + 20) 60); [unfold amem_rng in *; lia | lia | cbn; lia |].
        unfold M1. apply (ck_tabs_rec Mw (H + 16) 64); [unfold amem_rng in *; lia | lia | cbn; lia | exact Tw]. }
      assert (C512_2 : cell s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { unfold M2, M1. apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C512w | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF2 : MFRAMEAH v hb g0 (ir_put (w_r w0)) (ir_put r1) M0 M2).
      { eapply MFRAMEAH_trans;
          [exact (mfah_step v hb g0 _ _ M0 Mb Mw MF0 MFw)
          | unfold M2, M1;
            apply (mfah_rec v hb g0 _ Mw _ 20 (Z_to_le_bytes 4 os));
              [apply (mfah_rec v hb g0 _ Mw Mw 16 (Z_to_le_bytes 4 xf));
                 [apply MFRAMEAH_of; apply MFRAMEA_refl | lia | cbn; lia | lia | lia]
              | lia | cbn; lia | lia | lia]
          | intros x Hx; exact Hx]. }
      destruct (os_crcG s c r1 R2 M2 T2 HM2 C512_2 HX RG Hck
                  ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                  ltac:(iaA_keepr; exact G25) ltac:(iaA_keepr; exact G23) ltac:(iaA_keepr; exact G29'))
        as (R3 & Mx & MS3 & Tx & HMx & C512x & HF3 & A25 & A13 & A29 & A19 & MFx).
      pose proof (recinv_mf v C RNG hb g0 _ M2 Mx (ir_put r1) RI2 Hput1 (MFx (ir_put r1))) as RIx.
      destruct (os_modeX_h w0 M0 hb g0 (gzh_set_os (gzh_set_xflags g xf) os) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1 s (ir_hold r1)) c r1
                  R3 Mx Tx HH0
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1; destruct (hcrc_on s); exact Hm)
                  RIx HMx C512x
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1; destruct (hcrc_on s); exact HX)
                  HF3
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1; destruct (hcrc_on s); exact RG)
                  A25 A13 ltac:(rewrite Z.shiftr_div_pow2 by lia; exact A29) A19 PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzOsM.os_s1; destruct (hcrc_on s);
                        cbn [iset_check is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  (mfah_step v hb g0 _ _ M0 M2 Mx MF2 (MFx (ir_put r1))) N4)
        as (R4 & M4 & pc4 & MS4 & POST).
      exists R4, M4, pc4. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
    Qed.

                                                                                                      
    Lemma os_fromQ_h : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) hb g0 g s c r n0 Rb Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> H <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA3.RECINV v RNG hb g0 g Mb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.LFIXcp v Rb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r <= 15 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->                                    
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA2.ios_Q) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.harm_postA v w0 hb g0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateHead.harm_OS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s H) c r, g)) R' M' pc'.
    Proof using C FP XCh.
      intros w0 M0 hb g0 g s c r n0 Rb Mb T HH0 Hm RI HM C512 HX HF H26 H22 H6 H23 H29 PI B15 SB0 MF0 N4.
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rbt & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rbt, Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
      pose proof (la_awin _ _ _ HM) as (_ & AWI & _).
      destruct (AWI ltac:(lia)) as (AWr & _). unfold amem_rng in AWr.
      assert (Hn47 : 0 <= I0 + ir_next r < 2 ^ 47) by (unfold SHB in AWr; lia).
      destruct (ios_pre RNG Mb Rb (I0 + ir_next r) (ir_have r) (ir_bits r) H26 H22 H6 ltac:(lia) ltac:(lia) ltac:(lia))
        as (R1 & MS1 & A25 & A10 & A12 & A13 & A11 & A17 & A15 & FR1).
      assert (HT1 : osh v (I0 + ir_next r) (ir_have r) (ir_bits r) (mkW s c r) R1).
      { unfold osh. cbv zeta. cbn [w_r].
        split; [unfold LFIXcp; iaA_keepr; repeat split; assumption|].
        split; [exact A11|]. split; [exact A15|]. split; [exact A10|]. split; [exact A17|].
        split; [exact A25|]. split; [iaA_keepr; exact H23|].
        split; [exact A12|]. split; [exact A13|]. split; [iaA_keepr; exact H6|].
        split; [iaA_keepr; exact H29|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact RG | exact B15]. }
      destruct (ios_loopn v C RNG FP (I0 + ir_next r) (ir_have r) (ir_bits r) s c r n0 R1 Mb HM HT1)
        as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & Ep & Eo & Er & Ei & El).
      - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdOs2.harm_OS_run_h s c r g H HH0 r1 HN).
        pose proof (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0) Mb HM eq_refl Ep Eo Er El) as HM1.
        cbn [wset_r] in HM1.
        assert (Hck : 0 <= is_check s < 2 ^ 64).
        { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
          pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
          unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
        destruct (os_tailG_h w0 M0 hb g0 g s c r1 n0 R2 Mb T HH0 Hm RI HM1 C512
                    (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HE2
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA3.pinvc_os_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck SB0
                    ltac:(rewrite Ep; exact MF0) ltac:(InflNb6a.a7nb_in HE2))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [| exact POST].
        exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdOs2.harm_OS_leave_h s c r g H (mkW s c r1) HN).
        pose proof (lmemA_next v (mkW s c (irset_next r n0)) r1 Mb C HM Ep Eo Er El
                      ltac:(cbn [w_r ir_put irset_next]; lia)) as HMw.
        cbn [wset_r] in HMw.
        set (Mw := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
        assert (MFw : MFRAMEA v (ir_put r) (ir_put r) Mb Mw)
          by (unfold Mw; apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]).
        pose proof (recinv_mf v C RNG hb g0 g Mb Mw (ir_put r) RI ltac:(lia) MFw) as RIw.
        exists R2, Mw, pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        apply (harm_leave_post v RNG w0 hb g0 g M0 Mw (mkW s c r1) R2 RIw);
          [| cbn [w_r]; rewrite Ep; exact (mfah_step v hb g0 _ _ M0 Mb Mw MF0 MFw) | cbn [w_s]; exact Hhd0].
        unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') Mw -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) Mw)
                  by (intros [] Y; exact Y);
                exact (Eta r1 HMw)|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [exact SB0 | exact LR].
    Qed.
  End X.
End P20.

Theorem harm_OS_simAT_of : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzRecA2.harm_EXTRA_coreAT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmT6a.harm_stmtAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.OS.
Proof.
  intros XCh. unfold harm_stmtAT. intros v RNG w Rb Mb hb g T C FP HH0 HC Hm HE PI HR.
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (dispatch_h_OS' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (recinv_init v RNG hb g Mb HC HR) as RI.
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ PI) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdLoop.pinvc_head0 _ _ _ _ _ PI) as Hhd0. cbn [w_s] in Hhd0.
  destruct (ios_nb v C RNG FP s c r Rb Mb HM HF HV RG H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdOs2.harm_OS_run_h s c r g (ca_hd v) HH0 r1 HN).
    pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) Mb HM eq_refl Ep Eo Er El) as HM1.
    cbn [wset_r] in HM1.
    assert (NI32 : 0 <= ca_NI v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (NO32 : 0 <= ca_NO v < 2 ^ 32).
    { pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). lia. }
    assert (Hck : 0 <= is_check s < 2 ^ 64).
    { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
      pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
      unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HCk & _). exact HCk. }
    destruct (os_tailG_h v C RNG FP XCh (mkW s c r) Mb hb g g s c r1 (ir_next r) R1 Mb T HH0 Hm RI HM1 C512
                (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HH
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzOsA3.pinvc_os_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN) Hck ltac:(cbn [w_s]; apply sbA_refl)
                ltac:(cbn [w_r]; rewrite Ep; apply MFRAMEAH_of; apply MFRAMEA_refl)
                ltac:(InflNb6a.a7nb_in HH))
      as (R2 & M2 & pc2 & MS2 & POST).
    exists R2, M2, pc2. split; [| exact POST].
    rewrite ios_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflHdOs2.harm_OS_leave_h s c r g (ca_hd v) (mkW s c r1) HN).
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
    pose proof (fa_ofA_bounds (ca_sp v)) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (lmemA_next v (mkW s c r) r1 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia)) as HMw.
    cbn [wset_r] in HMw.
    set (Mw := wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))) in *.
    assert (HP : arm_postA v (mkW s c r) Mb (ALeave (mkW s c r1)) R1 Mw pca_leave).
    { cbn [arm_postA]. split; [reflexivity|].
      split.
      - unfold loop_postA.
        split; [exists (ir_ret r1); cbn [InflCallC.lfix w_r];
                assert (Eta : forall r', LMEMA v (mkW s c r') Mw -> LMEMA v (mkW s c (irset_ret r' (ir_ret r'))) Mw)
                  by (intros [] Y; exact Y);
                exact (Eta r1 HMw)|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
        split; [apply sbA_refl | exact LR].
      - cbn [w_r]. rewrite Ep. unfold Mw.
        apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]. }
    exists R1, Mw, pca_leave. split; [rewrite ios_A_eq; exact MS1|].
    exact (harm_post_of0A v C RNG hb g (mkW s c r) (ALeave (mkW s c r1)) Mb R1 Mw pca_leave HC
             ltac:(cbn; exact Hhd0) ltac:(cbn; lia) ltac:(cbn; lia) HR HP).
Qed.
End FXG.
