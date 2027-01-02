(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DsFrameSAU ASpPresSAU AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_keepWA A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A16_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_walk SAU_A22_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A22_proof SAU_A22_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A22_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmNoteRetSA.
Lemma args n r leftv tin (a6 a7:word):0<=n<2^64 -> -2^31<=r<2^31 -> 0<=leftv<2^64 -> 0<=tin<2^64 ->
 A_nsiteS.args_staticA ([wz n;wz r;wz leftv;wz tin;a6;a7]++[]) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu n;OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i r;OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu leftv;OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu tin].
Proof.
 intros n0 r0 l0 t0;cbn [app A_nsiteS.args_staticA];split;[|split;[|split;[|split;[|exact I]]]];unfold A_nsiteS.arg_staticA in *;split;try assumption;
 first [assumption|rewrite Z_to_bv_unsigned;unfold bv_wrap,bv_modulus;change (Z.of_N 64) with 64;first [apply Z.mod_small;assumption|apply Z.mod_mod_divide;exists (2^32);reflexivity]].
Qed.
Section SyncNote.
Context {rc:runConstT}.
Variable RESV:list (Z*Z).
Variable librep:mem->DS->list Z->list ablk3->list ablk3->Prop.
Variable hp:option zobj->Z->Prop.
Variable AI:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Lemma note :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_siteA_stmt librep hp AI ->
    NT22_stmt RESV librep hp AI.
  Proof.
    intros SITE F FB RNG d0 d s m c sv slot hnv z ist pv n rcv leftv tin t0 t1 t2 a6 a7 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST SRC RM NR RCR LFT TIN FRM.
    destruct CTX as (AOK & ESP & BK & LSV & AR).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    pose proof MC as MO0. apply MemInvAc_iff in MO0. destruct MO0 as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (ASITE & SF0 & SF3 & _).
    pose proof (actx_okA_site F AOK) as AS0.
    pose proof AS0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB & _).
    pose proof (v_below16 F AS0) as VLO.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hgetA.amem_rng_bnd _ _ RVA) as [VA0 VA47].
    destruct RM as (AR0 & GZ0 & MF & DI).
    assert (NRU : 0 <= n < 2^64) by lia.
    assert (STK1 : ac_sp (arm_ctxA F FB) - ARM_STACK_A + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A
                   <= ac_s1 F).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A, ARM_STACK_A, SAU_DS_FRAME in *. lia. }
    assert (STK2 : ac_s1 F + 8 * zlength (@nil word) <= ac_sp (arm_ctxA F FB) - 32).
    { change (ac_sp (arm_ctxA F FB)) with (ac_sp F). change (zlength (@nil word)) with 0.
      unfold SAU_DS_FRAME in ESP. lia. }
    assert (STK3 : ac_s1 F mod 16 = 0).
    { clear - A32 ESP. unfold SAU_DS_FRAME in ESP. rewrite ESP in A32. Z.div_mod_to_equations. lia. }
    assert (BYN : bytes_at psegsAUS m (ac_s1 F) (u64s (@nil word))).
    { assert (S1R : 0 <= ac_s1 F <= 2^64) by (unfold SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *; lia).
      first [ (apply bytes_at_nil; lia)
            | (change (u64s (@nil word)) with (@nil byte); apply bytes_at_nil; lia)
            | (cbn; first [exact I | lia | (apply bytes_at_nil; lia)]) ]. }
    assert (OB : d_out_bytes d + 239 < 2^63).
    { pose proof AR0 as ((_ & _ & OUT) & _).
      pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_out_bytesA _ _ _ MF) as OBM.
      unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz SAU22_RET_NOTE) = wz SAU22_RET_NOTE).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SAU22_RET_NOTE;
        [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity. }
    pose proof (SU_A22_proof.sync_line_r2_len n rcv leftv tin) as LEN.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { exact (SITE (arm_ctxA F FB) RNG d s m c SU_A22_proof.ZF_inf_sync_r2
               (SU_A22_proof.sync_line_r2 n rcv leftv tin)
               [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu n;
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_i rcv; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu leftv; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.PA_lu tin]
               SAU22_FMT (ac_s1 F) []
               (wz SAU22_RET_NOTE) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz n) (wz rcv) (wz leftv) (wz tin) a6 a7
               (wz FB) (wz (shadow_of FB)) (wz FB) (wz (pv+8)) (wz pv) (wz n) (wz rcv) s9 s10 s11 t3 t4 t5 t6 FR fc
               ASITE FPA MC SF0 SF3 STK1 STK2 STK3 BYN ltac:(vm_compute;reflexivity) (args n rcv leftv tin a6 a7 NRU RCR ltac:(lia) TIN)
               (SU_A22_proof.zline_inf_sync_r2 n rcv leftv tin NRU RCR ltac:(lia) TIN)
               ltac:(vm_compute;reflexivity) LEN
               (SU_A22_proof.sync_line_r2_bytes n rcv leftv tin) OB FRM). }
    intros r s' RNG' ms' (FPK & POST).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA in POST.
    destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
                      & EMS & FRM' & ED' & MC' & PR & MU & WM & ABOVE).
    subst ms'.
    assert (FPA' : fpA (arm_ctxA F FB) RNG').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc; [exact ASITE| exact MC| exact FPK| exact FPA]. }
    unfold cp_post22. split; [exact FPK|].
    match type of MC' with MemInvAc _ _ _ _ _ _ _ _ ?cc => exists b0, fc', m', cc end.
    split.
    { unfold ret22. exists (wz SAU22_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'.
      rewrite RPE. reflexivity. }
    split; [exact FRM'|].
    split.
    { split; [exact FPA'|]. split; [exact MC'|]. split.
      { exists lo, mid. unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_keepWA.rw_cells_agreeK;
          [exact DF|]. intros x HX. pose proof (rw_cells_bound psegsAUS _ _ _ DF) as RB. apply ABOVE. lia. }
      eapply dfk_pres16; [exact AOK| exact HP| exact PR| exact DK]. }
    split.
    { destruct SRC as (PV & SL & NTH & PW). split;[exact PV|];split;[exact SL|];split;[|exact PW].
      rewrite ED';unfold A_nsiteS.vnote_dA;cbv zeta;destruct (d_terse d);[|destruct (_ <? _)];exact NTH. }
    split.
    { eapply ASpPresSAU.presFA_weaken;[exact PR|]. intros a Ha;right;exact Ha. }
    split;[exact AR0|];split;[exact GZ0|]. rewrite ED'. split.
    - eapply (mf_vnote16 62);[exact MF|lia|exact (proj2 LEN)].
    - apply ArmNoteRetSA.dinv_vnoteA;[lia|exact OB|exact DI].
  Qed.
End SyncNote.
