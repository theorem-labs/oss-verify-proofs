(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS ZSerS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv PA_minvT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerFdSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis FD : TrampSysStmtSU.tramp_sysm_fd_infoSU_stmt.

  Theorem ser_fd_siteSU_gen : ser_fd_stmtSU ZSerS.ser_fdS librep hp.
  Proof using LR_FRAME_S LR_VM FD.
    unfold ser_fd_stmtSU, ser_stmtSU.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in AAB, ALO.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    assert (SE : stream = ZSerS.ser_fdS (d_t d) n) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; reflexivity).
    subst stream.
    unfold wz in *. unfold PS_cells0SU in S0. unfold K_FD.
    epose proof (ser_fd_raw_SU.dsl_ser_fd_specSU FD (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF) n [] (d_t d) m FR fc) as SPEC.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | clear - CE AL; lia
        | unfold RATP; rewrite unsigned_lit by lia; lia
        | unfold RATP; rewrite unsigned_lit by lia; clear - CE AL; lia
        | clear - A16; unfold SU_S_OFF; Z.div_mod_to_equations; lia | clear - CE ALO AL; unfold SU_S_OFF; lia
        | clear - AAB AB47; unfold SU_S_OFF; lia | clear; unfold SU_S_OFF; lia
        | exact S0 | exact SYS ]. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SYS' & SC').
    cbn [app] in SC'.
    set (W := [(ac_sp F - 80, ac_sp F); (ac_sp F + SU_S_OFF, ac_sp F + SU_S_OFF + 20)]) in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
    assert (MUT : munch (TSYS_IV :: W) m m').
    { eapply munch_weaken; [| exact MU]. unfold sub_fp, TSYS_IV. subst W. cbn [outside]. tauto. }
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { assert (WBV : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MUT| exact WM|].
      eapply disjT_tsys; [exact WBV| right; lia| right; unfold TrampSysStmt.SYS_END, SU_V_OFF; lia]. }
    assert (MC' : MemInvSUc librep hp F d s m' c).
    { eapply (minvc_step_tsys librep hp LR_FRAME_S LR_VM F d d s m m' W c c); try reflexivity;
        first [exact AOK| exact MC| exact MUT| exact WM| exact WB| exact MI'| exact ST'| exact SYS'| exact V'| exact REL| exact WF]. }
    unfold ser_postSU. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exists c; exact MC'|].
    split; [unfold PS_cellsNSU, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winVSU, winTRSU in *.
    - refine (conj _ (conj _ (conj _ I))); unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & R5).
      refine (conj _ (conj _ (conj _ I))); unfold SU_S_OFF, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ (conj _ I))); [unfold SU_S_OFF; lia| | unfold SU_S_OFF; lia].
      intros X. apply NU. left. unfold RDriver_iface.PLIB_W_LO, RDriver_iface.PLIB_W_HI. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in X. lia.
  Qed.
End SerFdSU.
