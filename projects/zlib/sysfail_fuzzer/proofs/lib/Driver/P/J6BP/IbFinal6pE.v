(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require InfBackMu InfBackX InfBackO InfBackStart. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBackArrs1 InfBackArrs6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.spec.zmodel Require InfBackXArms2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Segs6p Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbCtx6p IbLeaveF6p IbEntry2p IbMain6p IbE3Sp IbE3p IbPostSp IbPost6p IbArmStmt6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbPostSpE IbPost6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
#[local] Abbreviation mem := (word -> option byte).

Lemma wa_inf_blks : forall s L W C, LibInvD.inf_blks (InfBackArrs1.wa s L W C) = LibInvD.inf_blks s.
Proof. intros s L W C. destruct s; reflexivity. Qed.


Lemma wa_inf_blksS : forall s L W C, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks (InfBackArrs1.wa s L W C)
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks s.
Proof. intros s L W C. destruct s; reflexivity. Qed.

Section Final.
  Context {rc : runConstT}.
  Hypothesis MEMCPY_ALL : forall fx : OP.FPState, @Callee6p.memcpy_run6p fx.
  Hypothesis LEN_P : IbArmStmt6p.LEN_ARM_P.
  Hypothesis TAB_P : IbArmStmt6p.TAB_STEP_P.

  Theorem inf_back_PE : zib_libDPS.inflateBack_stmtS zib_libDPS.brep_infP.
  Proof.
    unfold zib_libDPS.inflateBack_stmtS.
    intros st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
           BR GA LBin RH RE RA MI ST AL LS SA A47 SPm TP RAm FR0 PV0 PVm PV64 SPV PVA ZC NULL NB N1 NIN BL BF IN31 IC31
           WC W0 W64 WB Ws Wl Wbytes Wn Sn CC CP0 CPm CP64 SPC CPA ICOK INB INP0 INP64 K1 K2 K3 CALLS DZC DZW DCW DFB
           DIN DNIN EI0 EN0 RR0.
     
    pose proof BR as (_ & _ & ? & ? & ? & ? & ? & ? & _ & AL1 & AL2 & AL3).
     
    pose proof (IbE3p.ib_e3 st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
                BR GA LBin RH RE RA MI ST AL LS SA A47 SPm TP RAm FR0 PV0 PVm PV64 SPV PVA ZC NULL NB N1 NIN BL BF IN31
                IC31 WC W0 W64 WB Ws Wl Wbytes Wn Sn CC CP0 CPm CP64 SPC CPA ICOK INB INP0 INP64 K1 K2 K3 CALLS DZC DZW
                DCW DFB DIN DNIN EI0 EN0 RR0) as X3.
    cbv zeta in X3.
    set (v := IbE3Sp.ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                pv S w cp inp nin bytes ic) in X3.
    destruct X3 as (CX & Lr & Wr & Cr & EL1 & EL2 & EL3 & SO & CM).
    set (ist' := InfBackArrs1.wa ist Lr Wr Cr) in SO, CM.
    assert (WN32 : IbCtx6p.bc_WN v = 32768) by reflexivity.
     
    assert (H2 : OP.getr (IbCtx6p.bc_R0 v) 2 = SymEx2Expr.zw (IbCtx6p.bc_sp v)).
    { cbn [v IbE3Sp.ib_cv IbCtx6p.bc_R0 IbCtx6p.bc_sp]. rewrite SymEx2Expr.zw_u. reflexivity. }
    assert (H10 : OP.getr (IbCtx6p.bc_R0 v) 10 = SymEx2Expr.zw (IbCtx6p.bc_ZP v)) by reflexivity.
    assert (H11 : OP.getr (IbCtx6p.bc_R0 v) 11 = SymEx2Expr.zw AddrPS.f_ib_in) by reflexivity.
    assert (H12 : OP.getr (IbCtx6p.bc_R0 v) 12 = SymEx2Expr.zw (IbCtx6p.bc_CP v)) by reflexivity.
    assert (H13 : OP.getr (IbCtx6p.bc_R0 v) 13 = SymEx2Expr.zw AddrPS.f_ib_out) by reflexivity.
    assert (H14 : OP.getr (IbCtx6p.bc_R0 v) 14 = SymEx2Expr.zw (IbCtx6p.bc_CP v)) by reflexivity.
     
    pose proof (@IbMain6p.ib_main (OP.mkFP F fc) v CX (MEMCPY_ALL (OP.mkFP F fc)) WN32
                  InfBackXArms2.back_step_xinv InfBackXArms2.back_step_oinv
                  (LEN_P (OP.mkFP F fc) v CX WN32) (TAB_P (OP.mkFP F fc) v CX)
                  m ist' win in_null bytes ic oc H2 H10 H11 H12 H13 H14 NULL
                  eq_refl eq_refl SO CM) as MAIN.
    cbv zeta in MAIN.
    destruct MAIN as (R' & M' & Mp & b' & I1 & MS & R10 & R2 & SV & G3 & G4 & MF & HM & O & EL & EW & EI & Ct & Cc & Cs
                      & Ch & AG).
    pose proof O as (_ & _ & _ & _ & O5 & O6 & O7 & O8 & O9).
     
    assert (ER : InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist' win in_null bytes ic oc
                   (zlength bytes + (if fst ic then 0 else zlength (snd ic)))
                 = (let b := InfBack.back_leave ZArmsGen.ib_out b' in let w := InfBack.b_w b in
                    InfBack.mkIBR (iset_self_blk (w_s w) (is_self_blk ist')) (is_window (w_s w)) (InfBack.b_i b)
                                  (InfBack.b_o b) (ir_ret (w_r w)))).
    { rewrite InfBackStart.inflateBack_m_start, EL. reflexivity. }
    rewrite ER in R10, Ct, Cc, Cs, Ch. cbv zeta in R10, Ct, Cc, Cs, Ch.
    cbn [InfBack.ibr_rc InfBack.ibr_outs] in R10, Ct, Cc, Cs, Ch.
     
    

    assert (EWIN : zib_libDPS.WIN_P = ZiBackStmtDP.WIN_P) by reflexivity.
    match goal with H : rw_cells psegsS m w [CB (Z.to_nat zib_libDPS.WIN_P) _] |- _ => rewrite EWIN in H end.
    eapply Exec.evt_mono.
    { apply (IbPost6pE.ib_postE st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo ab pv S w cp inp nin j1 j2 pad ist' win in_null bytes ic oc v R' M' Mp b' I1).
      all: try assumption.
      all: try reflexivity.
      all: first [ unfold ist'; rewrite InfBackArrs1.wa_self_blk; exact GA
                 | unfold ist'; rewrite wa_inf_blks; exact LBin
                 | exact MS | exact EL
                 | rewrite G3; reflexivity | rewrite G4; reflexivity
                 | exact (IbMain6p.ib_mframe_keep v CX m Mp MF)
                 | exact (conj O6 (conj O7 (conj O8 O9))) ]. }
    intros ms' Q. unfold IbPostSpE.ib_post_qE in Q.
    destruct Q as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
                   & j1' & j2' & EMS & FR0' & RCr & RH' & RE' & RA' & MI' & ST' & RP' & ZC' & WC' & CC' & OR' & WL' & _).
    pose proof (InfBackArrs6.inflateBack_m_arrays_free ZArmsGen.ib_in ZArmsGen.ib_out ist Lr Wr Cr win in_null bytes ic
                  oc (ZiBackStmtDP.ib_in_n bytes ic) AL1 AL2 AL3 EL1 EL2 EL3) as AF.
    cbv zeta in AF. destruct AF as (Erc & Ewin & Eins & Eouts).
    cbv zeta. rewrite <- Erc, <- Ewin, <- Eins, <- Eouts.
    unfold ZiBackStmtDP.zbX in RP' |- *. unfold ist' in RP'. rewrite wa_inf_blksS in RP'.
    exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m', j1', j2'.
    split; [exact EMS|]. split; [exact FR0'|]. split; [exact RCr|]. split; [exact RH'|]. split; [exact RE'|].
    split; [exact RA'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact RP'|]. split; [exact ZC'|].
    split; [exact WC'|]. split; [exact CC'|]. split; [exact OR'|]. split; [exact WL'|].
    intros j. pose proof (O5 j) as Wj. rewrite EW in Wj. exact Wj.
  Qed.
End Final.
