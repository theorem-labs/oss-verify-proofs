(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A47_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PutsLiteralAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import PutsDriverWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PutsDriverAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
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

Module UN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A47_note.

Tactic Notation "dbgN" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section NOTE47cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable CS47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> vmc -> list word -> Z -> list Z -> Prop.
  Variable PS47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Z -> list Z -> Prop.
  Variable E47 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variables kC kP kN : Z.

  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.

  Hypothesis KROOM47 : 0 <= kC /\ 0 <= kP /\ 0 <= kN /\ kC + kP + kN <= 64.
  Hypothesis KN47 : 1 <= kN.

  Lemma NOTE47_cl :
    PutsDriverAU.NOTE47_stmt RESV librep hp AI kC kP kN.
  Proof using NOTE KROOM47 KN47.
    try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.NOTE47_stmt.
    intros F FB RNG d0 d s m sv pv cv r en t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6 FR fc
           CTX ST RM CV' RR ER FRM.
    first [ destruct CTX as (AOK & ESP & BK & FB64 & LSV & RSV) | dbgN "N_CTX"; fail 1 ].
    first [ destruct ST as (c & FPA & MC & (lo & mid & DF) & DK & MI & GL) | dbgN "N_ST"; fail 1 ].
    first [ destruct RM as (ROOM0 & GZR0 & MF & DI & CAP & NB0) | dbgN "N_RM"; fail 1 ].
    pose proof KROOM47 as (KC0 & KP0 & KN0 & KPN).
    pose proof KN47 as KN1.
    first [ destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF) | dbgN "N_SITE"; fail 1 ].
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (UN.ps47_line_len cv r en) as LL.
    assert (OB : d_out_bytes d + 239 < 2^63).
    { first [ (destruct ROOM0 as ((HPC & HAN & HOB) & _); destruct MF; unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB; lia)
            | dbgN "N_OB"; fail 1 ]. }
    assert (PCD : d_pc d <= d_fe d).
    { first [ (destruct MF; lia) | dbgN "N_PCD"; fail 1 ]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.mNT47.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      first [ eapply (NOTE (arm_ctxA F FB) RNG d s m c UN.ZF_gz_puts47 (UN.ps47_line cv r en)
                        (UN.ps47_args cv r en) SA47_NFMT (ac_s1 F) [])
            | dbgN "N_CALL"; fail 1 ].
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - first [ (unfold arm_ctxA, push_fkA; cbn [ac_sp];
                 unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *; lia)
              | dbgN "N_STK1"; fail 1 ].
      - first [ (change (zlength (@nil word)) with 0; unfold arm_ctxA, push_fkA; cbn [ac_sp];
                 unfold SAU_DS_FRAME in *; lia)
              | dbgN "N_STK2"; fail 1 ].
      - first [ (clear - A32 ESP; unfold SAU_DS_FRAME in *; Z.div_mod_to_equations; lia) | dbgN "N_AL16"; fail 1 ].
      - first [ (cbn [u64s]; apply bytes_at_nil; unfold ARM_STACK_A, SAU_DS_FRAME in *; lia) | dbgN "N_NIL"; fail 1 ].
      - split;[|split;vm_compute;reflexivity].
        eapply LiteralDataAU.literal_checked;[vm_compute;reflexivity|exact MI|exact (proj1 GL)|exact (proj1 (proj2 (proj2 (proj2 FPA))))].
      - first [ exact (PutsLiteralAU.ps47A_args_static cv r en a5 a6 a7 CV' RR ER) | dbgN "N_ARGS"; fail 1 ].
      - first [ exact (UN.ps47_renders_args cv r en CV' RR ER) | dbgN "N_REND"; fail 1 ].
      - first [ exact (UN.ps47_fp_calls_args cv r en) | dbgN "N_FPC"; fail 1 ].
      - exact LL.
      - first [ exact (UN.ps47_line_bytes cv r en) | dbgN "N_LB"; fail 1 ].
      - exact OB.
      - exact FRM. }

    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    pose proof (ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    first [ destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
              as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
                  & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA')
          | dbgN "N_RET"; fail 1 ].
    cbn [fst snd] in ED, MC' |- *.
    assert (RP : ret_pc (wz SA47_RET_NOTE) = wz SA47_RET_NOTE).
    { first [ (apply bv_eq; vm_compute; reflexivity)
            | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [intro X; discriminate X| reflexivity]| vm_compute; reflexivity])
            | dbgN "N_RP"; fail 1 ]. }
    rewrite RP in EMS.
    pose proof MC' as MC2.
    destruct MC2 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.nt_post47. split; [exact FPK|].
    exists b0, fc', m'.
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.ret47.
      exists (wz SA47_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'.
      first [ exact EMS | dbgN "N_EMS"; fail 1 ]. }
    split; [exact FRM'|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.st47,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.st47c.
      first [ match type of MC' with MemInvAc _ _ _ _ _ _ _ _ ?c' => exists c' end | eexists ].
      first [ exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI0' GLOB')))))
            | dbgN "N_ST2"; fail 1 ]. }
    split; [exact PR'|].

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PutsDriverAU.room47.
    rewrite ED.
    split; [exact ROOM0|]. split; [exact GZR0|]. split; [| split; [| exact (conj CAP NB0)]].
    - first [ (eapply ArmKitPA.mf_monoA;
               [ eapply ArmKitPA.mf_transA;
                 [ exact MF
                 | apply ArmNoteRetSA.mf_vnoteA; [exact (proj2 LL)| exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact PCD]
                 | lia
                 | lia ]
               | lia ])
            | dbgN "N_MF"; fail 1 ].
    - first [ (apply ArmNoteRetSA.dinv_vnoteA;
               [ split; [exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact (proj2 LL)] | exact OB | exact DI ])
            | dbgN "N_DINV"; fail 1 ].
  Qed.
End NOTE47cl.
