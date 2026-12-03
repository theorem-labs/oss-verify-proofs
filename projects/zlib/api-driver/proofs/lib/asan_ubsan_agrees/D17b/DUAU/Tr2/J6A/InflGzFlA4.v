(* AU inflate library text. *)                                                                                                  
                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                                    
                                                                                                       
                                       
                                                                                                       
                                                                                                                    
                                                                                                           
                                                                                                                      
                                                                                                                    
                                                                                                        
                                                                 
                                                                                                                
                                                                                                               
                                                                                                          
                                                                                                                
                            
                                                                        
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzFlA4.v: LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): FLAGS without a record, over EXTRA's core:
   - disp_any: the dispatch from any arm's start (InflHead6a.ia_head_entry);
   - fl_bad_post: a BAD exit (flags := hold, next, strm->msg := the string, mode := BAD) to the dispatch;
   - fl_modeX: mode := TIME, into TIME's loop entry (InflGzTmA5.tm_fromQ);
   - fl_okX: after NEEDBITS(16) with the method and the reserved flags good, flags := hold, head = NULL, the header crc
     off or on (crc32(check, hbuf, 2)), then fl_modeX;
   - the model steps are U's InflGzFlM.arm_FLAGS_bad1 / _bad2 / _run / _leave; the state handed to TIME keeps pinvc
     (InflGzFlA3). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzFlM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzTmM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzFlA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflG1LibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzTmA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzFlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzFlA2.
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

Lemma disp_FLAGS : forall flush w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_FLAGS w.
Proof. intros flush w H. cbv beta iota zeta delta [dispatch abind gs]. rewrite H. reflexivity. Qed.

Lemma ifl_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_A.
Proof. reflexivity. Qed.

(** the low 32 bits of swrap32 *)
Lemma swrap32_mod : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 z mod 2 ^ 32 = z mod 2 ^ 32.
Proof.
  intros z. unfold swrap32, wrap32, two31. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma land_swrap32 : forall z k, 0 <= k < 2 ^ 32 -> Z.land k (Z.ones 32) = k -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 z) k = Z.land z k.
Proof.
  intros z k Hk Hm. rewrite <- (land_mod32 (swrap32 z) k Hk Hm), swrap32_mod. exact (land_mod32 z k Hk Hm).
Qed.

Lemma bytes4_swrap32 : forall z, Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 z) = Z_to_le_bytes 4 z.
Proof.
  intros z. rewrite <- (Mem.Z_to_le_bytes_mod 4 (swrap32 z) 32 ltac:(cbn; lia)), swrap32_mod.
  apply Mem.Z_to_le_bytes_mod. cbn; lia.
Qed.

Section P16.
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

  (** flags := a 32-bit signed value in FLAGS keeps LXA *)
  Lemma LXA_flset : forall s c r f, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> - 2 ^ 31 <= f < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags s f) c r).
  Proof.
    intros s c r f HX Hm Hf. unfold LXA in *.
    cbn [w_s w_c w_r iset_flags is_wrap is_wbits is_mode is_flags is_havedict is_back] in *.
    destruct HX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
    split; [right; right; right; split; [exact (X10 Hm) | exact Hf]|].
    split; [exact X5|]. split; [exact X6|]. split; [exact X7|]. split; [exact X8|]. split; [exact X9 | exact X10].
  Qed.

  (** LXA across FLAGS's fields into TIME *)
  Lemma LXA_flX : forall s c r s' r', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_in r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c r').
  Proof.
    intros s c r s' r' HX Hm E1 E2 E3 E4 Ei Er.
    pose proof HX as (_ & _ & _ & _ & _ & X6 & X7 & _). cbn [w_s w_c w_r] in X6, X7.
    apply (LXA_chg v s c r (iset_mode s' TIME) c r' HX); cbn [is_mode iset_mode is_wrap is_wbits is_flags is_havedict
                                                              is_back w_s w_c w_r];
      try rewrite Hm; try assumption.
    - unfold FLAGS, HEAD. discriminate.
    - unfold FLAGS, BAD. discriminate.
    - unfold live_modeA, TIME, SYNC. lia.
    - unfold bk_okA, TIME, LENEXT, DIST. split; intros E; discriminate E.
    - unfold TIME, FLAGS. discriminate.
    - rewrite Er. exact X6.
  Qed.

  (** the dispatch from any start, with the both entry registers a7 = have, s7 = hold, t0 = bits *)
  Lemma disp_any : forall (pc0 : Z) (w w' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) Rb Mb R1 M1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w' M1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v w' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') <= NI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) Mb M1 ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt w') R' M' pc'.
  Proof using C FP.
    intros pc0 w w' Rb Mb R1 M1 MS1 HM1 HX1 HF1 G17 G23 G5 Hmd Hput Hnx SB Ep MF1.
    destruct (ia_head_entry v C RNG w' R1 M1 FP HM1 HX1 HF1 G17 G23 G5 Hmd Hput Hnx) as (R2 & M2 & MS2 & HE2 & MF2).
    exists R2, M2, (pca_arm (is_mode (w_s w'))).
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    cbn [arm_postA]. split; [reflexivity|]. split; [exact HE2|]. split; [exact SB|].
    rewrite Ep. eapply MFRAMEA_trans; [exact MF1 | rewrite <- Ep; exact MF2].
  Qed.

  (** a BAD exit: flags := hold, strm->msg := a, mode := BAD, next into the frame cell 536, at the dispatch *)
  Lemma fl_bad_post : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (R0 : bvmap 5 word) s c r1 n0 Mb R2 m a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS)) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28)) (Z_to_le_bytes 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 48))
                                 (Z_to_le_bytes 8 a)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16209))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_ok m a -> -1 <= m <= 27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) M0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS)) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c m) r1)) R' M' pc'.
  Proof using C FP.
    intros w0 M0 R0 s c r1 n0 Mb R2 m a MS HM HX Hm RG HF G17 G23 G5 OK Hmsg SB0 MF0 Ep.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_sep_facts v C)
      as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) Mb (swrap32 (ir_hold r1)) C HM Hput) as K1.
    cbn [wset_s w_s] in K1. rewrite bytes4_swrap32 in K1.
    pose proof (lmemA_msg v _ _ m a C K1 ltac:(cbn [w_r wset_r wset_c wset_s]; lia) OK) as K2. cbn [wset_c w_c] in K2.
    pose proof (lmemA_upd_mode v _ _ BAD C K2 ltac:(cbn [w_r wset_r wset_c wset_s]; lia)) as K3. cbn [wset_s w_s] in K3.
    pose proof (lmemA_next v (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD) (icset_msg c m)
                                (irset_next r1 n0)) r1 _ C K3 eq_refl eq_refl eq_refl eq_refl
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K4.
    cbn [wset_r] in K4.
    pose proof (InflG1LibA.LXA_hbad v (iset_flags s (swrap32 (ir_hold r1))) c r1 m
                  (LXA_flset s c r1 _ HX Hm (swrap32_range _)) Hmsg) as HX4.
    apply (disp_any (pca_arm FLAGS) w0 _ R0 M0 R2 _ MS K4 HX4 HF G17 G23 G5).
    - cbn [w_s w_c wset_s wset_c wset_r is_mode iset_mode]. unfold HEAD, BAD, MEM. lia.
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. lia.
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. lia.
    - cbn [w_s w_c wset_s wset_c wset_r]. eapply sbA_trans; [exact SB0 |]. unfold same_blocksA.
      cbn [iset_mode iset_flags is_self_blk is_window_blk is_wbits]. repeat split; reflexivity.
    - cbn [w_r w_s w_c wset_r wset_s wset_c]. exact Ep.
    - eapply MFRAMEA_trans; [exact MF0 |].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]].
      eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; right; lia]].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia].
  Qed.

  (** from +0x270c: mode := TIME (InflGzFlA1.ifl_mode), then TIME's loop entry +0x2730 *)
  Lemma fl_modeX : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s1 c r1 n0 Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.RGA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s1 c r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TIME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0))) R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s1 c r1 n0 Rb Mb T HD0 Hm HM C512 HX HF RG G25 G26 G29 PIe SB0 MF0 Hp0 N4.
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
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ifl_mode Mb Rb FA S) as W. iaA_feed W.
    destruct W as (R2 & MS2 & B5 & B23 & FR2).
    assert (Hput1 : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_mode v (mkW s1 c (irset_next r1 n0)) Mb TIME C HM Hput1) as HM1.
    cbn [wset_s w_s] in HM1.
    pose proof (lmemA_rset v (mkW (iset_mode s1 TIME) c (irset_next r1 n0))
                  (irset_next (irset_bits (irset_hold r1 0) 0) n0) _ HM1 eq_refl eq_refl eq_refl eq_refl eq_refl) as HM2.
    cbn [wset_r] in HM2.
    set (M1 := wbytes Mb (zw (S + 8)) (Z_to_le_bytes 4 16182)) in *.
    assert (T1 : ck_tabs_shz0 M1)
      by (exact (ck_tabs_w v C Mb (S + 8) (Z_to_le_bytes 4 16182) T ltac:(lia) ltac:(cbn; lia)
                   ltac:(intros x Hx; cbn in Hx; right; right; right; lia))).
    assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    destruct (tm_fromQ v C RNG FP XC w0 M0 (iset_mode s1 TIME) c (irset_bits (irset_hold r1 0) 0) n0 R2 M1
                T1 HD0 eq_refl HM2 C512_1
                (LXA_flX s1 c r1 s1 _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                ltac:(unfold LFIXcp; iaA_keepr; repeat split; assumption)
                ltac:(cbn [ir_next irset_bits irset_hold]; iaA_keepr; exact G25)
                ltac:(cbn [ir_have irset_bits irset_hold]; iaA_keepr; exact G26)
                ltac:(cbn [ir_bits irset_bits irset_hold]; exact B5)
                ltac:(cbn [ir_hold irset_bits irset_hold]; exact B23)
                ltac:(iaA_keepr; exact G29)
                PIe ltac:(cbn [ir_bits irset_bits]; lia)
                ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                      cbn [iset_mode is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                ltac:(cbn [ir_put irset_bits irset_hold]; exact MF1) Hp0 ltac:(cbn [ir_next irset_bits irset_hold]; lia))
      as (R3 & M3 & pc3 & MS3 & POST).
    exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
  Qed.

  (** from +0xe3c after NEEDBITS(16), the method and the reserved flags good, no record *)
  Lemma fl_okX : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r1 n0 R1 Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA2.fse v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 57344 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->   (* HNE-2 A7: next past the pad *)
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_TIME (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TIME) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)))
           R' M' pc'.
  Proof using C FP XC.
    intros w0 M0 s c r1 n0 R1 Mb T HD0 Hm HM C512 HX HH Hm8 Hres PIe Hck SB0 MF0 Hp0 N4.
    pose proof HX as (X1 & _). cbn [w_s] in X1.
    pose proof HH as (HF & G25 & G26 & G12 & G23 & G29 & RG & B16).
    cbn [w_r] in G25, G26, G12, G23, B16.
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
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    assert (W28 : forall y : word, S + 28 <= bv_unsigned y < S + 32 -> Mb y <> None) by (intros y Hy; apply MS; lia).
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    (* flags := hold; a5 := S + 8 *)
    pose proof (ifl_ok Mb R1 FA S (ir_hold r1)) as W. iaA_feed W.
    destruct W as (R2 & MS2 & A15 & FR2).
    set (s1 := iset_flags s (swrap32 (ir_hold r1))) in *.
    assert (Hput1' : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) Mb (swrap32 (ir_hold r1)) C HM Hput1') as HM1.
    cbn [wset_s w_s] in HM1. rewrite bytes4_swrap32 in HM1.
    set (M1 := wbytes Mb (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1, MS2.
    pose proof (ck_tabs_w v C Mb (S + 28) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                  ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
    fold M1 in T1.
    assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
      by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
    assert (MF1 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 M1).
    { eapply MFRAMEA_trans; [exact MF0 |].
      apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]. }
    assert (HX1 : LXA v (mkW s1 c r1)) by exact (LXA_flset s c r1 _ HX Hm (swrap32_range _)).
    assert (Hm1 : is_mode s1 = FLAGS) by exact Hm.
    pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
    pose proof (la_sc _ _ _ HM1) as Sc1.
    pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as C48. cbn [is_head iset_head w_s] in C48.
    rewrite HD0 in C48.
    pose proof (ia_fs v _ _ 528 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C528.
    (* head = NULL *)
    pose proof (ifl_t0 M1 R2 FA S) as W. do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). repeat ia_feed1 W.
    destruct W as (R3 & MS3 & FR3).
    pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
    cbn [is_wrap iset_head w_s] in CW4.
    assert (Cw : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
    { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
      rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
    pose proof (ia_fs v _ _ 400 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C400.
    assert (L512 : Z.land (swrap32 (ir_hold r1)) 512 = Z.land (ir_hold r1) 512)
      by (apply land_swrap32; [lia | reflexivity]).
    clear X1 DZF' DSF' DZS' DNZ DZS DZF.
    destruct (Z.eq_dec (Z.land (ir_hold r1) 512) 0) as [H512|H512];
      [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
    3: {
      (* the header crc on *)
      set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
      assert (Efl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (ir_hold r1) = iset_check s1 c1)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1, hcrc_on; fold s1; cbn [is_flags is_wrap s1 iset_flags];
            unfold s1; cbn [is_flags is_wrap iset_flags]; rewrite L512;
            rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
      rewrite Efl. rewrite Efl in PIe.
      assert (W8 : forall z, 0 <= wrap8 z < 256)
        by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
      assert (Hc1 : 0 <= c1 < 2 ^ 64)
        by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
      pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
      cbn [is_check iset_head iset_flags w_s] in Cck.
      pose proof (ia_fs v _ _ 352 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C352.
      pose proof (ia_fs v _ _ 160 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C160.
      pose proof (la_map_N _ _ _ HM1) as MN. unfold mapped, IA_NFR in MN.
      assert (WN1 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M1 y <> None)
        by (intros y Hy; apply MN; lia).
      pose proof (ifl_hc_on M1 R3 FA S (ir_hold r1) (is_wrap s)) as W. iaA_feed W.
      specialize (W NF ((S + 56) / 2 ^ 3) (is_check s)). iaA_feed W.
      destruct W as (R4 & MS4 & K1 & K10 & K11 & K12 & K19 & K20 & FR4).
      set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
      pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1')
        as K2b.
      pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                    Hput1') as HM2.
      set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                        (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
        in HM2, MS4.
      assert (T2 : ck_tabs_shz0 M2).
      { unfold M2.
        apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
        apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
      { unfold d. apply rdn2_cellsA; [lia | lia | |].
        - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                             | left; cbn; lia].
        - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
      destruct (gz_crc_callA2 v C RNG FP _ R4 M2 d ifl_K (is_check s) T2 HM2 Hput1'
                  ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                  K10 K11 K12)
        as (R5 & M3 & MS5 & A10 & A2 & FR5 & HM3 & MF3 & T3 & AG).
      assert (A10' : getr R5 10 = zw c1).
      { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzLib.bytes2_val _ _). }
      pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
      pose proof (ia_fs v _ _ 352 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C352_3.
      pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
      pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480_3.
      pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
      assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
        by (intros y Hy; apply MS3'; lia).
      pose proof (ifl_hc_ret M3 R5 FA S FK c1 ((S + 56) / 2 ^ 3)) as W. iaA_feed W.
      destruct W as (R6 & MS6 & B1 & B15 & B29 & FR6).
      pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1') as HM4. cbn [wset_s w_s] in HM4.
      pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
      assert (C512_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 512) 8
                         (Z.shiftr (S + 108) 3)).
      { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply (frame_cell_call v C M2 M3 512 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
        apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
        apply cell_write_other; [exact C512_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
      assert (MF4 : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
      { eapply MFRAMEA_trans;
          [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
        eapply MFRAMEA_trans; [| exact (MF3 (ir_put r1))].
        eapply MFRAMEA_trans; [exact MF1 |]. unfold M2.
        eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
        apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
      destruct (fl_modeX w0 M0 (iset_check s1 c1) c r1 n0 R6 _ T4 HD0 ltac:(cbn [is_mode iset_check]; exact Hm1) HM4
                  C512_4 ltac:(exact HX1)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(exact RG)
                  ltac:(iaA_keepr; exact G25) ltac:(iaA_keepr; exact G26)
                  ltac:(rewrite Z.shiftr_div_pow2 by lia; exact B29)
                  PIe
                  ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, s1;
                        cbn [iset_check iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                  MF4 Hp0 N4)
        as (R7 & M7 & pc7 & MS7 & POST).
      exists R7, M7, pc7. split; [| exact POST].
      exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
               (mstepsF_trans s6a_segs RNG _ _ _ MS4 (mstepsF_trans s6a_segs RNG _ _ _ MS5
                 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7))))). }
    all: assert (Efl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2 s (ir_hold r1) = s1)
           by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1, hcrc_on; fold s1; unfold s1; cbn [is_flags is_wrap iset_flags];
               rewrite L512;
               first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
               reflexivity).
    all: rewrite Efl; rewrite Efl in PIe.
    all: assert (MS4 : exists R4, mstepsF s6a_segs RNG (mkst R3 (zw ifl_C) M1 s6a_rom) (mkst R4 (zw ifl_F) M1 s6a_rom)
                         /\ (forall q, reg_in q [10; 11]%bv = false -> getr R4 q = getr R3 q)).
    1: { pose proof (ifl_hc_off M1 R3 S (ir_hold r1) (is_wrap s)) as W. iaA_feed W.
         destruct W as (R4 & MS4 & FR4).
         exists R4. split; [exact MS4|].
         intros q Hq. apply FR4. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    2: { pose proof (ifl_hc_w0 M1 R3 FA S (ir_hold r1) (is_wrap s)) as W. iaA_feed W. exact W. }
    all: destruct MS4 as (R4 & MS4 & FR4).
    all: destruct (fl_modeX w0 M0 s1 c r1 n0 R4 M1 T1 HD0 Hm1 HM1 C512_1 HX1
                     ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption) RG
                     ltac:(iaA_keepr; exact G25) ltac:(iaA_keepr; exact G26) ltac:(iaA_keepr; exact G29)
                     PIe
                     ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA, s1;
                           cbn [iset_flags is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                     MF1 Hp0 N4)
           as (R5 & M5 & pc5 & MS5 & POST).
    all: exists R5, M5, pc5.
    all: split; [| exact POST].
    all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
                  (mstepsF_trans s6a_segs RNG _ _ _ MS4 MS5))).
  Qed.

  (** the two BAD exits from +0xe3c (after NEEDBITS(16)), to the dispatch *)
  Lemma fl_badX : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (R0 : bvmap 5 word) s c r1 n0 R1 Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS)) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA1.ifl_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_next r1 n0)) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA2.fse v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) M0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 8 <> 8 ->
     exists R' M' pc',
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS)) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_unknown_compression_method) r1)) R' M' pc')
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1 mod 2 ^ 8 = 8 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) 57344 <> 0 ->
        exists R' M' pc',
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS)) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_flags s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_unknown_header_flags_set) r1)) R' M' pc').
  Proof using C FP.
    intros w0 M0 R0 s c r1 n0 R1 Mb MS0 HM HX Hm HH SB0 MF0 Ep.
    pose proof HH as (HF & G25 & G26 & G12 & G23 & G29 & RG & B16).
    cbn [w_r] in G25, G26, G12, G23, B16.
    pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
    assert (W28 : forall y : word, S + 28 <= bv_unsigned y < S + 32 -> Mb y <> None) by (intros y Hy; apply MS; lia).
    pose proof (ia_fs v _ _ 448 _ HM ltac:(unfold ia_fslots; ia_inl)) as C448.
    pose proof (ia_fs v _ _ 480 _ HM ltac:(unfold ia_fslots; ia_inl)) as C480.
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    assert (Hput : 0 <= ir_put (irset_next r1 n0) <= NO) by (cbn [ir_put irset_next]; lia).
    pose proof (lmemA_upd_flags v (mkW s c (irset_next r1 n0)) Mb (swrap32 (ir_hold r1)) C HM Hput) as K1.
    cbn [wset_s w_s] in K1. rewrite bytes4_swrap32 in K1.
    set (M1 := wbytes Mb (zw (S + 28)) (Z_to_le_bytes 4 (ir_hold r1))) in K1.
    pose proof (ia_fs v _ _ 224 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C224.
    pose proof (ia_fs v _ _ 504 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C504.
    rewrite ShadowSym.shadow_of_div in C504. unfold SHB in C504.
    pose proof (ia_fs v _ _ 488 _ K1 ltac:(unfold ia_fslots; ia_inl)) as C488. unfold BAD in C488.
    pose proof (la_sh _ _ _ K1) as (Zs1 & Zz1 & _).
    pose proof (la_map_S _ _ _ K1) as MS1. unfold mapped in MS1.
    pose proof (la_map_Z _ _ _ K1) as MZ1. unfold mapped in MZ1.
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M1 y <> None)
      by (intros y Hy; apply (la_map_f _ _ _ K1); lia).
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M1 y <> None) by (intros y Hy; apply MS1; lia).
    assert (WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M1 y <> None) by (intros y Hy; apply MZ1; lia).
    assert (POST : forall m a R2,
      mstepsF s6a_segs RNG (mkst R1 (zw ifl_X) Mb s6a_rom)
        (mkst R2 (zw pca_disp)
           (wbytes (wbytes (wbytes M1 (zw (ZP + 48)) (Z_to_le_bytes 8 a)) (zw (S + 8)) (Z_to_le_bytes 4 16209))
                   (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) s6a_rom) ->
      LFIXA v R2 -> getr R2 17 = zw (ir_have r1) -> getr R2 23 = zw (ir_hold r1) -> getr R2 5 = zw (ir_bits r1) ->
      MsgA.msgA_ok m a -> -1 <= m <= 27 ->
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R0 (zw (pca_arm FLAGS)) M0 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v w0 M0 (ARun tt (mkW (iset_mode (iset_flags s (swrap32 (ir_hold r1))) BAD) (icset_msg c m) r1))
             R' M' pc').
    { intros m a R2 MS2 HF2 G17' G23' G5' OK Hmsg.
      exact (fl_bad_post w0 M0 R0 s c r1 n0 Mb R2 m a (mstepsF_trans s6a_segs RNG _ _ _ MS0 MS2) HM HX Hm RG
               HF2 G17' G23' G5' OK Hmsg SB0 MF0 Ep). }
    split.
    - intros M8.
      pose proof (ifl_bm Mb R1 FA S (ir_hold r1)) as W. iaA_feed W.
      destruct W as (R2 & MS2 & A15 & FR2).
      fold M1 in MS2.
      pose proof (ifl_bad_m M1 R2 FA S ZP (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W. iaA_feed W.
      destruct W as (R3 & MS3 & B17 & B5 & FR3).
      apply (POST MSG_unknown_compression_method AddrAU.d_inflate____str__2 R3 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      + unfold LFIXA. iaA_keepr. repeat split; assumption.
      + exact B17.
      + iaA_keepr. exact G23.
      + exact B5.
      + right. vm_compute. repeat (first [left; reflexivity | right]).
      + unfold MSG_unknown_compression_method. lia.
    - intros M8 Hres.
      pose proof (ifl_bf Mb R1 FA S (ir_hold r1)) as W. iaA_feed W.
      destruct W as (R2 & MS2 & A15 & FR2).
      fold M1 in MS2.
      pose proof (ifl_bad_f M1 R2 FA S ZP (I0 + ir_next r1) (ir_have r1) (ir_bits r1)) as W. iaA_feed W.
      destruct W as (R3 & MS3 & B17 & B5 & FR3).
      apply (POST MSG_unknown_header_flags_set AddrAU.d_inflate____str__4 R3 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      + unfold LFIXA. iaA_keepr. repeat split; assumption.
      + exact B17.
      + iaA_keepr. exact G23.
      + exact B5.
      + right. vm_compute. repeat (first [left; reflexivity | right]).
      + unfold MSG_unknown_header_flags_set. lia.
  Qed.
End P16.

Theorem arm_FLAGS_simAT_of : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA5.arm_EXTRA_coreAT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtA0TN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.FLAGS.
Proof.
  intros XC. unfold InflArmN6a.arm_stmtA0TN. intros v RNG w Rb Mb NPw T HD0 C FP Hm HE PI.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.   (* HNE-2 A7 *)
  destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite (disp_FLAGS (ca_flush v) (mkW s c r) Hm).
  pose proof HE as (HM & HX & (HF & HV & _ & _) & C512 & H29).
  pose proof (RGA_of_pinvc v _ PI N4) as RG.
  pose proof RG as (_ & _ & _ & _ & _ & _ & Rput & _). cbn [w_s w_c w_r] in Rput.
  pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
  assert (NI32 : 0 <= ca_NI v < 2 ^ 32) by lia. assert (NO32 : 0 <= ca_NO v < 2 ^ 32) by lia.
  destruct (ifl_nb v C RNG FP s c r Rb Mb HM HF HV RG H29)
    as (R1 & r1 & [(HN & MS1 & HH) | (HN & MS1 & LR)] & Ep & Eo & Er & Ei & El).
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.arm_FLAGS_leave s c r (mkW s c r1) HN).
       pose proof (ia_lay v C) as (HFA & HFAa & HFsp & _).
       pose proof (lmemA_next v (mkW s c r) r1 Mb C HM Ep Eo Er El ltac:(cbn [w_r]; lia)) as HMw.
       cbn [wset_r] in HMw.
       exists R1, (wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))), pca_leave.
       split; [rewrite ifl_A_eq; exact MS1|].
       cbn [arm_postA]. split; [reflexivity|].
       split.
       + unfold loop_postA.
         split; [exists (ir_ret r1); cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.lfix w_r];
                 assert (Eta : forall r', LMEMA v (mkW s c r')
                                            (wbytes Mb (zw (fa_ofA (ca_sp v) + 536)) (Z_to_le_bytes 8 (ca_I0 v + ir_next r1)))
                                  -> LMEMA v (mkW s c (irset_ret r' (ir_ret r')))
                                           (wbytes Mb (zw (fa_ofA (ca_sp v) + 536))
                                              (Z_to_le_bytes 8 (ca_I0 v + ir_next r1))))
                   by (intros [] H; exact H);
                 exact (Eta r1 HMw)|].
         split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
         split; [apply sbA_refl | exact LR].
       + cbn [w_r]. rewrite Ep.
         apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]. }
  pose proof HH as (_ & _ & _ & _ & _ & _ & RG1 & _).
  pose proof RG1 as (_ & _ & _ & Rb1 & Rhold1 & _). cbn [w_r] in Rb1, Rhold1.
  assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
    by (pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
  pose proof (lmemA_rset v (mkW s c r) (irset_next r1 (ir_next r)) Mb HM eq_refl Ep Eo Er El) as HM1.
  cbn [wset_r] in HM1.
  pose proof (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) as HX1.
  assert (L255 : Z.land (swrap32 (ir_hold r1)) 255 = ir_hold r1 mod 2 ^ 8).
  { rewrite land_swrap32 by first [lia | reflexivity]. change 255 with (Z.ones 8). apply Z.land_ones. lia. }
  assert (LRES : Z.land (swrap32 (ir_hold r1)) 57344 = Z.land (ir_hold r1) 57344)
    by (apply land_swrap32; [lia | reflexivity]).
  destruct (fl_badX v C RNG FP (mkW s c r) Mb Rb s c r1 (ir_next r) R1 Mb ltac:(rewrite ifl_A_eq; exact MS1) HM1 HX1 Hm
              HH ltac:(cbn [w_s]; apply sbA_refl) ltac:(cbn [w_r]; apply mfA_refl) ltac:(cbn [w_r]; exact Ep))
    as (BM & BF).
  destruct (Z.eq_dec (ir_hold r1 mod 2 ^ 8) 8) as [M8|M8].
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.arm_FLAGS_bad1 s c r r1 HN ltac:(rewrite L255; exact M8)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1.
       exact (BM M8). }
  destruct (Z.eq_dec (Z.land (ir_hold r1) 57344) 0) as [F0|F0].
  2: { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.arm_FLAGS_bad2 s c r r1 HN ltac:(rewrite L255; exact M8) ltac:(rewrite LRES; exact F0)).
       unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.fl_s1. exact (BF M8 F0). }
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzFlM.arm_FLAGS_run s c r r1 HN ltac:(rewrite L255; exact M8) ltac:(rewrite LRES; exact F0)).
  assert (Hck : 0 <= is_check s < 2 ^ 64).
  { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
    pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
    unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
  destruct (fl_okX v C RNG FP XC (mkW s c r) Mb s c r1 (ir_next r) R1 Mb T HD0 Hm HM1 C512 HX1 HH M8 F0
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzFlA3.pinvc_fl_run _ _ _ _ NI32 NO32 s c r r1 PI Hm HN ltac:(rewrite L255; exact M8)
                 ltac:(rewrite LRES; exact F0)) Hck ltac:(cbn [w_s]; apply sbA_refl)
              ltac:(cbn [w_r]; rewrite Ep; apply mfA_refl) ltac:(cbn [w_r]; lia) ltac:(InflNb6a.a7nb_in HH))
    as (R2 & M2 & pc2 & MS2 & POST).
  exists R2, M2, pc2. split; [| exact POST].
  rewrite ifl_A_eq. exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2).
Qed.
End FXG.
