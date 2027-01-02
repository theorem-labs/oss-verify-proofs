(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_rawz_raw_SU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Local Lemma to_bytes_unsigned_prSU : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

Section SerRawzSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.

  Local Lemma ser_rawz_genSU : forall kind, kind = K_RAW \/ kind = K_ZBUF -> ser_stmtSU librep hp kind ser_bytes_streamfSU.
  Proof using LR_FRAME LR_VM LR_BYTES.
    intros kind KK F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in AAB, ALO.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    assert (OB : o = ZO_raw stream \/ o = ZO_zbuf stream) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; tauto).
    assert (HPo : h_p (nthN i (d_h d) h_empty) = Some o) by (rewrite NTH; reflexivity).
    destruct (LR_BYTES m d (pws c) LA LBL i o stream LR Hi HPo OB) as (HN & BY & (p & A0 & t & INA & EP & SZ)).
    rewrite NTH in HN. cbn [h_n] in HN.
    assert (SB0 : Forall (fun b => 0 <= b < 256) stream).
    { pose proof (di_bytes _ DI) as DB. rewrite Forall_forall in DB.
      apply (DB (nthN i (d_h d) h_empty)); [| rewrite HPo; destruct OB as [-> | ->]; [left| right]; reflexivity].
      rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
    assert (INAL : In (p, A0, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INAL) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    assert (LEN : Z.of_nat (length (to_bytes stream)) = n) by (rewrite HN; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZN : 0 <= zlength stream) by (unfold zlength; lia).
    unfold wz in *. unfold PS_cells0SU in S0.
    epose proof (ser_rawz_raw_SU.dsl_ser_rawz_specSU (ac_sp F) (ac_lo F) kind (ac_sp F + SU_S_OFF) (nthN i (pws c) 0) n [] (to_bytes stream)
                   m FR fc) as SPEC.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | unfold K_RAW, K_ZBUF in KK; exact KK
        | clear - A16; unfold SU_S_OFF; Z.div_mod_to_equations; lia | clear - CE ALO AL; unfold SU_S_OFF; lia
        | clear - AAB AB47; unfold SU_S_OFF; lia | clear; unfold SU_S_OFF; lia
        | exact BY | rewrite EP; clear - B1; lia | exact LEN | rewrite EP; clear - B4 SZ CE HN ZN; lia
        | exact S0 ]. }
    intros ms' PO. destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & m' & -> & MU & WM & MI' & ST' & SC').
    cbn [app] in SC'. rewrite (to_bytes_unsigned_prSU stream SB0) in SC'.
    set (W := [(ac_sp F - 64, ac_sp F); (ac_sp F + SU_S_OFF, ac_sp F + SU_S_OFF + 20)]) in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
     
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      eapply wbelow_disjoint; [exact WB| right; lia]. }
    assert (SO' : stdout_file m' (ps_so s)) by (eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]).
    assert (SCR' : scratch_ok m' d LA).
    { eapply (PA_fr_lib.scratch_ok_frame s (ac_lb F ++ LA ++ LBL) m m' W d d LA); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| ].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - subst W. unfold SU_S_OFF. constructor; [left; cbn; lia| constructor; [left; cbn; lia| constructor]]. }
    assert (WA : warm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) []).
    { subst W. unfold SU_S_OFF, SU_V_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia| apply warm_nil]. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    assert (MC' : MemInvSUc librep hp F d s m' c).
    { eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d s s m m' W [] c c LA LBL);
        try first [exact V'| exact V| exact REL| exact WF| exact CH| exact HP| exact BRK| exact LR| exact AEF| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SB| exact AUX| exact GZ| exact AOK
                  | exact MU| exact WM| exact WA| exact SI| exact MI'| exact ST'| exact SO'| exact SCR'| reflexivity]. }
    unfold ser_postSU. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, t3, t4, t5, t6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exists c; exact MC'|].
    split; [unfold PS_cellsNSU, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. subst W. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winVSU, winTRSU in *.
    - refine (conj _ (conj _ I)); lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      refine (conj _ (conj _ I)); unfold SU_S_OFF; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ I)); unfold SU_S_OFF; lia.
  Qed.

  Theorem ser_rawz_siteSU_gen : ser_rawz_stmtSU librep hp.
  Proof using LR_FRAME LR_VM LR_BYTES.
    split; apply ser_rawz_genSU; [left| right]; reflexivity.
  Qed.
End SerRawzSU.
