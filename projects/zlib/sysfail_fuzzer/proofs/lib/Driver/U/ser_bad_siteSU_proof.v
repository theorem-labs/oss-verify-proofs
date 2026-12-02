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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SerBadSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_bad_raw_SU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerBadGenSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

  Theorem ser_bad_siteSU_gen : ser_bad_stmtSU librep hp.
  Proof.
    unfold ser_bad_stmtSU. intros F d s c k ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc m AOK MI KR KN ESP EGP ETP ERA EA0 FRM0.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LRP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & PRL
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_DS_FRAME in ALO.
    subst sp a0. unfold wz in *.
    eapply (ser_bad_raw_SU.tr_ser_defaultU _ (ac_sp F) (ac_lo F) k m FR fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
      [exact ST| lia| lia| exact MEMI| exact KR| exact KN| ].
    intros m' ST' MU WM MI'. apply evt_done.
    set (W := [(ac_sp F - 64, ac_sp F)]) in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F)) by (subst W; repeat constructor; cbn; lia).
     
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      eapply wbelow_disjoint; [exact WB| right; unfold SU_V_OFF; lia]. }
    assert (SO' : stdout_file m' (ps_so s)) by (eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]).
    assert (SCR' : scratch_ok m' d LA).
    { eapply (PA_fr_lib.scratch_ok_frame s (ac_lb F ++ LA ++ LBL) m m' W d d LA); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| ].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - subst W. constructor; [left; cbn; lia| constructor]. }
    assert (WA : warm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) []).
    { subst W. apply warm_cons_stk; [lia| unfold SU_V_OFF; lia| apply warm_nil]. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    assert (MC' : MemInvSUc librep hp F d s m' c).
    { eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d s s m m' W [] c c LA LBL);
        try first [exact V'| exact V| exact REL| exact WF| exact CH| exact HP| exact BRK| exact LRP| exact AEF| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact PRL| exact SYS| exact SB| exact AUX| exact GZB| exact AOK
                  | exact MU| exact WM| exact WA| exact SI| exact MI'| exact ST'| exact SO'| exact SCR'| reflexivity]. }
    unfold ser_badpostSU.
    exists t0, t1, t2, a1, (Z_to_bv 64 5), a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m'.    
    split; [reflexivity|]. split; [exact FRM0|]. split; [exists c; exact MC'|].
     
    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB|].
    destruct HC as [[H1 H2]|[HC|[HC _]]]; unfold winVSU, winTRSU in *.
    - right. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      left. lia.
    - unfold GLOBALS_TOP in HC. left. lia.
  Qed.
End SerBadGenSU.
