(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.                       
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZtRepP ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT P_serkinfBT P_serki1T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Section PKInf.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis ZI : zi_libDP srep_inf.
   
  Hypothesis MARK : ZiStmt2DPE.inflateMark_stmtP_e srep_inf.

  Lemma p_dsl_ser_kinf_spec : forall (SPF lo ab A pv n S : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m : mem) (errv : word) (junk : list byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo SPF -> ATOP <= lo -> lo + ZI_STACK_P + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= ab -> ab <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 -> x4 = Z_to_bv 64 RATP -> frm0 fc ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 -> pscellsS m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF - 64) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    

    zsrep m pv S z -> 0 <= n < 2^64 ->
     
    rw_cells psegsS m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    is_whave ist <= 32768 ->    
    evt psegsS (pkinf_post srep_inf x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F x1 SPF lo ab A LB st L HA pv z ist s
                 (ZSerPub.ser_inf_pub n z ist) m errv)
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB RA TP FRM A8 ASP AV SC SREP HP ERR AUX P0 P8 PCR PBL FPLO ZS NR
           SW PSW STW WH32.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ZI_STACK_P in LOSP.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
    assert (PVLO : pv + 112 <= lo) by (pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); lia).
    subst x4.
     
    eapply pki_s1; [exact MI| exact ST| exact CE| lia| exact A16| lia| exact RA| exact A8| exact ASP| exact AV| exact SC
                   | exact P0| exact P8| exact PVLO| exact ZS| exact NR|].
    intros m1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 j12 MI1 ST1 FR1 SC1 MU1 WM1.
     
    assert (SREP1 : srep_inf m1 L HA pv z ist)
      by (eapply srep_inf_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU1; rewrite wa_unsigned by lia; cbn; lia).
    assert (HP1 : RHEAP st LB m1)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv).
    assert (ERR1 : rw_cells psegsS m1 RERRNO [C4 errv])
      by (eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| cbn; unfold RERRNO in *; lia]).
    assert (AUX1 : rauxv_ok m1 ab)
      by (eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|];
          apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv).
    assert (SW1 : rw_cells psegsS m1 SERWINP [CB (Z.to_nat 32768) junk])
      by (eapply rw_cells_transport; [exact SW| exact MU1| exact WM1| cbn; unfold SERWINP in *; lia]).
    assert (PRA : rpres LB SPF (pkinf_X SPF lo A) m m1)
      by (eapply prpres_of_munch_k; [exact MU1| exact WM1|]; intros a Ha NX; unfold pkinf_X in NX; cbn [outside];
          repeat split; try exact I; intros HH; apply NX; lia).
     
    assert (PCR' : rclient_range LB (SPF + -64) pv ZSTRM_SIZE')
      by (destruct PCR as [X|[X|X]]; [exfalso; lia| right; left; exact X| right; right; exact X]).
     
    eapply evt_mono.
    { eapply (pkinf_tail srep_inf srep_inf_frame ZI MARK SPF lo ab A pv st LB L HA z ist).
      1: exact MI1. 1: exact ST1. 1: exact CE. 1: lia. 1: exact A16. 1: exact AB. 1: exact ABB. 1: exact FRM. 1: exact RA.
      1: exact A8. 1: exact ASP. 1: exact AV. 1: exact FR1. 1: exact SC1.
      1: exact SREP1. 1: exact HP1. 1: exact ERR1. 1: exact AUX1.
      1: exact P0. 1: exact P8. 1: exact PCR'. 1: exact PBL. 1: exact FPLO.
      1: exact SW1. 1: exact PSW. 1: exact STW. 1: exact WH32. 1: exact PRA. }
    intros ms' HK. unfold pkinf_post in HK |- *. unfold ZSerPub.ser_inf_pub, ZSerPub.ser_zhead in *.
    cbv delta [DslBytes.byte] in HK |- *. rewrite <- ?app_assoc in HK. rewrite <- ?app_assoc.
    lazymatch goal with |- ?G => let T := type of HK in
      tryif constr_eq_nounivs G T then exact HK else (idtac "NEQ-GOAL" G; idtac "NEQ-HYP" T; fail 1 "pkinf: not syntactic") end.
  Qed.
End PKInf.
