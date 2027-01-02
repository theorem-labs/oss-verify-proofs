(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl SAU_A52_note TellBodyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A52_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Ltac exact_last_prem52 T :=
  lazymatch T with
  | ?A -> ?B => lazymatch B with
               | _ -> _ => exact_last_prem52 B
               | _ => exact A
               end
  end.
Ltac exact_prem2_52 T := lazymatch T with _ -> ?A -> _ => exact A end.

Section Arm52Cl.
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

  Hypothesis NOTE : LiteralNoteAU.note_site_literal librep hp AI.
  Hypothesis HGET0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_siteSAU_stmt librep hp AI.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.

   
  Lemma NT52_closeSA :
    ltac:(let T := type of (@TellBodyAU.sa52_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_last_prem52 T).
  Proof using NOTE.
    intros F FB RNG d0 d s m sv v t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM VR FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.tell_lineSU_len v) as LL.
    assert (OB : d_out_bytes d + 239 < 2^63).
    { destruct ROOM0 as ((HPC & HAN & HOB) & _). destruct MF. unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB. lia. }
    assert (PCD : d_pc d <= d_fe d) by (destruct MF; lia).
    unfold TellBodyAU.mNT52.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (NOTE (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.FMT_gz_tellSU _
                [PA_li v] SA52_FMT (ac_s1 F) []).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia.
      - clear - A32 ESP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - pose proof SAU_A52_note.tl52A_fmt_static as HC.
        apply Bool.andb_true_iff in HC as (HN & PASS). apply Bool.andb_true_iff in HN as (ROW & NUL).
        apply Z.eqb_eq in NUL. split; [|exact (conj NUL PASS)].
        eapply LiteralDataAU.literal_checked; [exact ROW| | |].
        + destruct MC as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM. tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H : glob_shzSAU m => proj1 H). unfold A_minvA.MemInvAo in MM. tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FPA)))).
      - exact (SAU_A52_note.tl52A_args_static v a3 a4 a5 a6 a7 VR).
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.line_gz_tellSU v VR).
      - exact (SAU_A52_note.tl52A_fp_calls_args v).
      - exact LL.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.SU_A52_H.tell_lineSU_bytes v).
      - exact OB.
      - exact FRM. }
     
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    pose proof (ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
          & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA').
    cbn [fst snd] in ED, MC' |- *.
    assert (RP : ret_pc (wz SA52_RET_NOTE) = wz SA52_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RP in EMS.
    unfold TellBodyAU.nt_post52. split; [exact FPK|].
    exists b0, fc', m'.
    split.
    { unfold TellBodyAU.ret52.
      exists (wz SA52_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'. exact EMS. }
    split; [exact FRM'|].
    split.
    { eexists. split; [exact FPA'|]. split; [exact MC'|]. split; [exists lo, mid; exact DF'| exact DK']. }
    split; [exact PR'|].
    rewrite ED.
    split; [exact ROOM0|]. split; [exact GZR0|]. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 1 d0 d _ MF
               (ArmNoteRetSA.mf_vnoteA _ d (proj2 LL) (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL)) PCD)
               ltac:(lia) ltac:(lia)).
    - apply ArmNoteRetSA.dinv_vnoteA; [split; [exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact (proj2 LL)]| exact OB| exact DI].
  Qed.

   
  Lemma GQ52_closeSA :
    ltac:(let T := type of (@TellBodyAU.sa52_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_prem2_52 T).
  Proof using HGET0 LR_KINDS.
    intros F FB RNG d s m sv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc CTX ST RM FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & _).
    assert (LE : d_pc d <= d_fe d) by (destruct MF; lia).
    assert (LP : 0 < zlength (d_prog d)) by exact (proj2 ROOM0).
    pose proof (SAU_A54_cl.v_below_s1_54 F AOK ESP) as VB.
    assert (LRm : exists ps LA LBL, librep m d ps LA LBL).
    {  
      destruct MC as (LA & LBL & errv & MO).
      pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _).
      do 3 eexists. exact LR. }
    unfold TellBodyAU.mGQ52, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.ArmsGzqS.gzq_handle.
    eapply SAU_A54_cl.implMDA_bindD54c.
    { unfold arm_regsSAU.
      eapply (HGET0 (arm_ctxA F FB) RNG d s m c OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ (ac_s1 F)).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact LP.
      - cbn. tauto.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia. }
     
    intros w d' s' RNG' ms' (FK & PO).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_postSAU in PO.
    cbn [fst snd] in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & EMS & ES & ED & MC' & A0R & FOUND & MU & WM & PRW).
    subst s' d'.
    assert (RPC : ret_pc (wz SA52_RET_HGET) = wz SA52_RET_HGET) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RPC in EMS.
    set (pc1 := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
    assert (MF1 : mfSA 0 d (sd_pc d pc1)) by exact (SAU_A54_cl.mf_pc1_54 d LE).
    assert (DI1 : dinv (sd_pc d pc1)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv d _); [| exact LE| exact DI].
      unfold pc1. rewrite SAU_A54_cl.hg_next54. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.u8D_prstep. }
    assert (FPA' : fpA F RNG').
    { first [change (fpA (arm_ctxA F FB) RNG') | idtac].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact SITE| exact MC'| exact FK| exact FPA]. }
    assert (DF' : dframeA F FB lo mid sv m').
    { eapply ArmFrameKitSA.dframeA_keepSA; [exact LSV| exact DF| exact MU| exact WM|].
      change (V_A (arm_ctxA F FB)) with (V_A F). cbn [disjoint_from fst snd].
      repeat (split; [lia|]); exact I. }
    assert (DK' : dfkA FB m') by exact (SAU_A54_cl.dfk_client54 librep hp AI F FB RNG d s m m' c AOK BK MC DK PRW).
    assert (PR' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
    { eapply ArmFrameKitSA.presFA_weakenSA; [| exact PRW]. intros a H. unfold winArmSAU. right. exact H. }
    destruct w as [[slot e]|]; cbv beta iota in EMS, A0R, FOUND |- *.
    - destruct FOUND as (SL & EE & HK & HPN & HPV & PV0).
      assert (IN : In e (d_h d)).
      { rewrite EE in HPN |- *. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in HPN |- *.
        destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [L|L].
        - apply nth_In. exact L.
        - rewrite nth_overflow in HPN by exact L. cbn in HPN. exfalso. exact (HPN eq_refl). }
      destruct LRm as (ps & LA & LBL & LRm).
      destruct (LR_KINDS m d ps LA LBL e LRm IN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HG).
      rewrite HG. cbv beta iota.
      apply (SAU_A54_cl.implMDA_run54c RNG' _ (fun d0 : DS => (Some (slot, h_n e, g), d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      unfold TellBodyAU.gq_post52. cbn [fst snd].
      split; [exact FK|].
      exists (nthN slot (pws c) 0), fc, m', (set_pc c pc1).
      split.
      { rewrite EMS. unfold TellBodyAU.ret52, arm_regsSAU. do 16 eexists. reflexivity. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|].
      split; [exact (conj ROOM0 (conj GZR0 (conj MF1 DI1)))|].
      unfold TellBodyAU.gzslot52.
      split; [lia|]. split; [exact SL|]. split.
      + rewrite SAU_A54_cl.hg_dh54, <- EE. exact HG.
      + first [reflexivity | (destruct c; reflexivity)].
    - apply (SAU_A54_cl.implMDA_run54c RNG' _ (fun d0 : DS => (None, d0))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      unfold TellBodyAU.gq_post52. cbn [fst snd].
      split; [exact FK|].
      exists 0, fc, m', (set_pc c pc1).
      split.
      { rewrite EMS. unfold TellBodyAU.ret52, arm_regsSAU. do 16 eexists. reflexivity. }
      split; [exact FRM|].
      split; [exact (conj FPA' (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))|].
      split; [exact PR'|].
      split; [exact (conj ROOM0 (conj GZR0 (conj MF1 DI1)))| reflexivity].
  Qed.
End Arm52Cl.
