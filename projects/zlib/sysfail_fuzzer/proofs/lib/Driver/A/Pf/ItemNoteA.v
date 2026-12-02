(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A45_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemLiteralA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
Local Notation wz z := (Z_to_bv 64 z).

Module UN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A45_note.

Tactic Notation "dbgN" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LiteralFormatA LiteralNoteA LiteralDataA.
Section NOTE49cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variables kP kN : Z.

  Hypothesis NOTE : LiteralFormatA.statement librep hp AI.

  Hypothesis KROOM49 : 0 <= kP /\ 0 <= kN /\ kP + kN <= 64.
  Hypothesis KN49 : 1 <= kN.

  Lemma NOTE49_cl :
    SA_A45_proof.NOTE45_stmt RESV librep hp AI kP kN.
  Proof using NOTE KROOM49 KN49.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.NOTE45_stmt.
    intros F FB RNG d0 d s m sv zw sz ni r en ov t0 t1 t2 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM SR NIR RR ER FRM.
    first [ destruct CTX as (AOK & ESP & BK & LSV & RSV) | dbgN "N_CTX"; fail 1 ].
    first [ destruct ST as (c & FPA & MC & ((lo & mid & DF) & CELL) & DK & MI & GL) | dbgN "N_ST"; fail 1 ].
    first [ destruct RM as (ROOM0 & GZR0 & MF & DI & CAP) | dbgN "N_RM"; fail 1 ].
    pose proof KROOM49 as (KP0 & KN0 & KPN).
    pose proof KN49 as KN1.
    first [ destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF) | dbgN "N_SITE"; fail 1 ].
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (ob:=if ov then 1 else 0).
    assert (OS:-2^31<=ob<2^31) by (unfold ob;destruct ov;lia).
    pose proof (UN.fw45_line_len sz ni ob r en) as LL.
    assert (CV' : 0 <= sz < 2^64 /\ 0 <= ni < 2^64) by (first [ lia | dbgN "N_CV"; fail 1 ]).
    assert (OB : d_out_bytes d + 239 < 2^63).
    { first [ (destruct ROOM0 as ((HPC & HAN & HOB) & _); destruct MF; unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB; lia)
            | dbgN "N_OB"; fail 1 ]. }
    assert (PCD : d_pc d <= d_fe d).
    { first [ (destruct MF; lia) | dbgN "N_PCD"; fail 1 ]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.mNT45.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSA.
      first [ eapply (NOTE (arm_ctxA F FB) RNG d s m c UN.ZF_gz_fwrite45 (UN.fw45_line sz ni ob r en)
                        (UN.fw45_args sz ni ob r en) SA45_FMT (ac_s1 F) [])
            | dbgN "N_CALL"; fail 1 ].
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - first [ (unfold arm_ctxA, push_fkA; cbn [ac_sp];
                 unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.NOTE_STACK_A, SA_DS_FRAME in *; lia)
              | dbgN "N_STK1"; fail 1 ].
      - first [ (change (zlength (@nil word)) with 0; unfold arm_ctxA, push_fkA; cbn [ac_sp];
                 unfold SA_DS_FRAME in *; lia)
              | dbgN "N_STK2"; fail 1 ].
      - first [ (clear - A32 ESP; unfold SA_DS_FRAME in *; Z.div_mod_to_equations; lia) | dbgN "N_AL16"; fail 1 ].
      - first [ (cbn [u64s]; apply bytes_at_nil; unfold ARM_STACK_A, SA_DS_FRAME in *; lia) | dbgN "N_NIL"; fail 1 ].
      - pose proof ItemLiteralA.fmt as FMT. apply Bool.andb_true_iff in FMT as (H1 & PASS). apply Bool.andb_true_iff in H1 as (ROW & NUL). apply Z.eqb_eq in NUL.
        split; [|exact (conj NUL PASS)]. eapply LiteralDataA.literal_checked;[exact ROW| | |].
        + destruct MC as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM;tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H:glob_shzSA m=>proj1 H). unfold A_minvA.MemInvAo in MM;tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FPA)))).

      - first [ exact (ItemLiteralA.fw45_args_static sz ni ob r en a7 (proj1 CV') (proj2 CV') OS RR ER) | dbgN "N_ARGS"; fail 1 ].
      - first [ exact (UN.fw45_renders sz ni ob r en (proj1 CV') (proj2 CV') OS RR ER) | dbgN "N_REND"; fail 1 ].
      - first [ exact (UN.fw45_fp_calls sz ni ob r en) | dbgN "N_FPC"; fail 1 ].
      - exact LL.
      - first [ exact (UN.fw45_line_bytes sz ni ob r en) | dbgN "N_LB"; fail 1 ].
      - exact OB.
      - exact FRM. }

    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    pose proof (ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    first [ destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
              as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
                  & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA')
          | dbgN "N_RET"; fail 1 ].
    cbn [fst snd] in ED, MC' |- *.
    assert (RP : ret_pc (wz SA45_RET_NOTE) = wz SA45_RET_NOTE).
    { first [ (apply bv_eq; vm_compute; reflexivity)
            | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [intro X; discriminate X| reflexivity]| vm_compute; reflexivity])
            | dbgN "N_RP"; fail 1 ]. }
    assert (CELL':rw_cells psegsAS m' (ac_s1 F+80) [C8 zw]).
    { destruct PO as (y1&y2&y3&y4&y5&y6&y7&y8&y9&y10&y11&y12&y13&y14&y15&ff&fcx&mx&EQ&FM&ER0&MI0&PR0&MU&WM&SAME).
      assert (M:mx=m') by (rewrite EQ in EMS;injection EMS;trivial). subst mx.
      eapply RtCellsHeapA.rw_cells_keep;[exact CELL|]. intros a B. change (ac_s1 F+80<=a<ac_s1 F+80+8) in B.
      split;[unfold Mem.mrd;rewrite (SAME a) by (unfold SA_DS_FRAME in ESP;lia);reflexivity|exact (WM (Mem.wa a))]. }
    rewrite RP in EMS.
    pose proof MC' as MC2.
    destruct MC2 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.nt_post45. split; [exact FPK|].
    exists b0, fc', m'.
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45.
      exists (wz SA45_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'.
      first [ exact EMS | dbgN "N_EMS"; fail 1 ]. }
    split; [exact FRM'|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c.
      first [ match type of MC' with MemInvAc _ _ _ _ _ _ _ _ ?c' => exists c' end | eexists ].
      first [ exact (conj FPA' (conj MC' (conj (conj (ex_intro _ lo (ex_intro _ mid DF')) CELL') (conj DK' (conj MI0' GLOB')))))
            | dbgN "N_ST2"; fail 1 ]. }
    split; [exact PR'|].

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.room45.
    rewrite ED.
    split; [exact ROOM0|]. split; [exact GZR0|]. split; [| split; [| exact CAP]].
    - first [ (eapply ArmKitPA.mf_monoA;
               [ eapply ArmKitPA.mf_transA;
                 [ exact MF
                 | apply ArmNoteRetSA.mf_vnoteA; [exact (proj2 LL)| exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact PCD]
                 | exact KP0
                 | lia ]
               | lia ])
            | dbgN "N_MF"; fail 1 ].
    - first [ (apply ArmNoteRetSA.dinv_vnoteA;
               [ split; [exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact (proj2 LL)] | exact OB | exact DI ])
            | dbgN "N_DINV"; fail 1 ].
  Qed.
End NOTE49cl.
