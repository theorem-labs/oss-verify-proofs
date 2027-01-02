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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiBackStmtDU ZiBackRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u Callee6u CalleeKits6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Callee6i Itab6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IbCtx6 IbLeaveF6 IbEntry2 IbMain6 IbE3S IbE3 IbPostS IbPost6 IbA_DistCopy IbA_LenInv IbFfokBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require IbPostSE IbPost6E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zib_libDUSU.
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

  Theorem inf_back_UE : zib_libDUSU.inflateBack_stmtSU zib_libDUSU.brep_infU.
  Proof using.
    unfold zib_libDUSU.inflateBack_stmtSU.
    intros st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
           BR GA LBin RH RE RA MI ST AL LS SA A47 SPm TP RAm FR0 PV0 PVm PV64 SPV PVA ZC NULL NB N1 NIN BL BF IN31 IC31
           WC W0 W64 WB Ws Wl Wbytes Wn Sn CC CP0 CPm CP64 SPC CPA ICOK INB INP0 INP64 K1 K2 K3 CALLS DZC DZW DCW DFB
           DIN DNIN EI0 EN0 RR0.
                                                                                                       
    pose proof BR as (_ & _ & ? & ? & ? & ? & ? & ? & _ & AL1 & AL2 & AL3).
                                                                                       
    pose proof (IbE3.ib_e3 st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo ab pv S w cp inp nin j1 j2 pad ist win in_null bytes ic oc
                BR GA LBin RH RE RA MI ST AL LS SA A47 SPm TP RAm FR0 PV0 PVm PV64 SPV PVA ZC NULL NB N1 NIN BL BF IN31
                IC31 WC W0 W64 WB Ws Wl Wbytes Wn Sn CC CP0 CPm CP64 SPC CPA ICOK INB INP0 INP64 K1 K2 K3 CALLS DZC DZW
                DCW DFB DIN DNIN EI0 EN0 RR0) as X3.
    cbv zeta in X3.
    set (v := IbE3S.ib_cv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                pv S w cp inp nin bytes ic) in X3.
    destruct X3 as (CX & Lr & Wr & Cr & EL1 & EL2 & EL3 & SO & CM).
    set (ist' := InfBackArrs1.wa ist Lr Wr Cr) in SO, CM.
    assert (WN32 : IbCtx6.bc_WN v = 32768) by reflexivity.
                                                    
    assert (H2 : OP.getr (IbCtx6.bc_R0 v) 2 = SymEx2Expr.zw (IbCtx6.bc_sp v)).
    { cbn [v IbE3S.ib_cv IbCtx6.bc_R0 IbCtx6.bc_sp]. rewrite SymEx2Expr.zw_u. reflexivity. }
    assert (H10 : OP.getr (IbCtx6.bc_R0 v) 10 = SymEx2Expr.zw (IbCtx6.bc_ZP v)) by reflexivity.
    assert (H11 : OP.getr (IbCtx6.bc_R0 v) 11 = SymEx2Expr.zw AddrUS.f_ib_in) by reflexivity.
    assert (H12 : OP.getr (IbCtx6.bc_R0 v) 12 = SymEx2Expr.zw (IbCtx6.bc_CP v)) by reflexivity.
    assert (H13 : OP.getr (IbCtx6.bc_R0 v) 13 = SymEx2Expr.zw AddrUS.f_ib_out) by reflexivity.
    assert (H14 : OP.getr (IbCtx6.bc_R0 v) 14 = SymEx2Expr.zw (IbCtx6.bc_CP v)) by reflexivity.
                                 
    pose proof (@IbMain6.ib_main (OP.mkFP F fc) v CX Itab6u.itable_run6_ok CalleeKits6u.memcpy_run6u_ok WN32
                  InfBackXArms2.back_step_xinv InfBackXArms2.back_step_oinv
                  (@IbA_LenInv.len_arm_inv (OP.mkFP F fc) v CX (@IbA_DistCopy.dcopy_arm (OP.mkFP F fc) v CX) WN32
                     IbFfokBk.ffok_bk)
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
                                                  
                                                                                                                 
                                                                                                     
    assert (EWIN : zib_libDUSU.WIN_U = ZiBackStmtDU.WIN_U) by reflexivity.
    match goal with H : rw_cells psegsUS m w [CB (Z.to_nat zib_libDUSU.WIN_U) _] |- _ => rewrite EWIN in H end.
    eapply Exec.evt_mono.
    { apply (IbPost6E.ib_postE st LB L m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               lo ab pv S w cp inp nin j1 j2 pad ist' win in_null bytes ic oc v R' M' Mp b' I1).
      all: try assumption.
      all: try reflexivity.
      all: first [ unfold ist'; rewrite InfBackArrs1.wa_self_blk; exact GA
                 | unfold ist'; rewrite wa_inf_blks; exact LBin
                 | exact MS | exact EL
                 | rewrite G3; reflexivity | rewrite G4; reflexivity
                 | exact (IbMain6.ib_mframe_keep v CX m Mp MF)
                 | exact (conj O6 (conj O7 (conj O8 O9))) ]. }
    intros ms' Q. unfold IbPostSE.ib_post_qE in Q.
    destruct Q as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
                   & j1' & j2' & EMS & FR0' & RCr & RH' & RE' & RA' & MI' & ST' & RP' & ZC' & WC' & CC' & OR' & WL' & _).
    pose proof (InfBackArrs6.inflateBack_m_arrays_free ZArmsGen.ib_in ZArmsGen.ib_out ist Lr Wr Cr win in_null bytes ic
                  oc (ZiBackStmtDU.ib_in_n bytes ic) AL1 AL2 AL3 EL1 EL2 EL3) as AF.
    cbv zeta in AF. destruct AF as (Erc & Ewin & Eins & Eouts).
    cbv zeta. rewrite <- Erc, <- Ewin, <- Eins, <- Eouts.
    unfold ZiBackStmtDU.zbX in RP' |- *. unfold ist' in RP'. rewrite wa_inf_blksS in RP'.
    exists t0', t1', t2', a1, a2, a3, a4, a5', a6', a7', t3', t4', t5', t6', fc', m', j1', j2'.
    split; [exact EMS|]. split; [exact FR0'|]. split; [exact RCr|]. split; [exact RH'|]. split; [exact RE'|].
    split; [exact RA'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact RP'|]. split; [exact ZC'|].
    split; [exact WC'|]. split; [exact CC'|]. split; [exact OR'|]. split; [exact WL'|].
    intros j. pose proof (O5 j) as Wj. rewrite EW in Wj. exact Wj.
  Qed.
End Final.
