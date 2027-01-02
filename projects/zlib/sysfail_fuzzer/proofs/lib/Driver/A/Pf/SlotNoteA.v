(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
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

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SlotOutputA ErrnoSlotA GzipNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require LiteralFormatA LiteralDataA LiteralNoteA.
Section Note.
  Context {rc : runConstT}.
  Definition format_ok a fmt := (LiteralDataA.literal_check a (removelast fmt) && (last fmt 1 =? 0) && A_nsiteS.PL.pass1_ok fmt)=true.
  Local Lemma call_literal : LiteralFormatA.statement librep hp AI.
  Proof. apply LiteralNoteA.note_call_literal;first [operation_cell|operation_runtime]. Qed.

  Definition post F FB RNG (d:DS) (s:PStateA) m (sv:list word) (ret:Z)
      (rcw s6 s7 s8 s9 s10 s11:word) off sb w c line (d':DS) (s':PStateA) RNG' ms' :=
    AFpZone.fpk (ac_L F) RNG RNG' /\
    exists (a0:word) (fc':bv 32) (m':mem) (c':vmc),
      SA_A37_proof.ret37 F FB rcw ret a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
      /\ frm0 fc' /\ ErrnoSlotA.at_slot F FB RNG' d' s' c' sv off m' sb w
      /\ d' = A_nsiteS.vnote_dA true line d /\ c'=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_vmc 1 c line
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_vnote.vnote_emitted c (zlength line))
      /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m' /\ munch (A_nsiteS.noteWA (arm_ctxA F FB) (ac_s1 F)) m m' /\ wmono psegsAS m m' /\ mfSA 1 d d' /\ dinv d'.
  Lemma after F FB RNG (d:DS) (s:PStateA) m c (sv:list word) off sb w ret line
      (rcw s6 s7 s8 s9 s10 s11:word) (u:unit) d' s' RNG' ms' :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> off mod 8=0 -> ArmLocalKitSA.slot_okA off 4 (off/8) 1 ->
    ErrnoSlotA.at_slot F FB RNG d s c sv off m sb w -> dinv d -> d_pc d<=d_fe d -> d_out_bytes d+239<2^63 -> zlength line<=239 ->
    AFpZone.fpk (ac_L F) RNG RNG' ->
    A_nsiteS.note_postA librep hp AI (arm_ctxA F FB) d c line m (ac_s1 F) (wz ret) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz (V_A F)) rcw s6 s7 s8 s9 s10 s11 (u,d') s' RNG' ms' ->
    post F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 off sb w c line d' s' RNG' ms'.
  Proof.
    intros RPC AOK ESP BK LSV O8 SLOT ES DI PCD OB LL FPK PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' &
      EMS & FRM' & ED & MC' & PV & MU & WM & KP).
    destruct (SlotOutputA.output F FB RNG RNG' d d' s s' m m' c _ sv off sb w AOK ESP BK LSV O8 SLOT ES FPK MC' PV WM KP) as (ES' & PR').
    cbn [fst snd] in ED, MC' |- *.
    rewrite RPC in EMS. unfold post. split;[exact FPK|]. exists b0,fc',m'. eexists. split.
    { unfold SA_A37_proof.ret37. exists (wz ret),u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,FR'. exact EMS. }
    split;[exact FRM'|]. split;[exact ES'|]. split;[exact ED|]. split;[reflexivity|]. split;[exact PR'|]. split;[exact MU|]. split;[exact WM|].
    assert (NN:0<=zlength line) by (unfold zlength;lia). rewrite ED. split.
    - exact (ArmNoteRetSA.mf_vnoteA _ d LL ltac:(lia) PCD).
    - apply ArmNoteRetSA.dinv_vnoteA;[lia|exact OB|exact DI].
  Qed.
  Lemma note F FB RNG (d:DS) (s:PStateA) m c (sv:list word) off sb w (ret a:Z) (fmt line:list Z) (args:list parg)
      (rcw t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> off mod 8=0 -> ArmLocalKitSA.slot_okA off 4 (off/8) 1 -> ErrnoSlotA.at_slot F FB RNG d s c sv off m sb w -> dinv d -> d_pc d<=d_fe d ->
    d_out_bytes d+239<2^63 -> frm0 fc -> format_ok a fmt ->
    A_nsiteS.args_staticA [a2;a3;a4;a5;a6;a7] args ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> fp_calls (length fmt) fmt args=[] ->
    1<=zlength line<=239 -> Forall (fun ch=>0<=ch<256) line ->
    ImplA.implMDA RNG (znote psa_so set_so_psa line d) s
      (fun x s' RNG' ms'=>post F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 off sb w c line (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz a)
        a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
  Proof.
    intros RPC AOK ESP BK LSV O8 SLOT ES DI PCD OB FRM FMT ARGS REN FPC LL BY.
    pose proof ES as (FPA & MC & _).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply ImplAKit.implMDA_mono.
    { unfold arm_regsSA.
      eapply (call_literal (arm_ctxA F FB) RNG d s m c fmt line args a (ac_s1 F) []).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.NOTE_STACK_A, SA_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SA_DS_FRAME in *. lia.
      - clear - A32 ESP. unfold SA_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SA_DS_FRAME in *. lia.
      - apply Bool.andb_true_iff in FMT as (H1 & PASS). apply Bool.andb_true_iff in H1 as (ROW & NUL). apply Z.eqb_eq in NUL.
        split; [|exact (conj NUL PASS)]. eapply LiteralDataA.literal_checked;[exact ROW| | |].
        + destruct MC as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM;tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H:glob_shzSA m=>proj1 H). unfold A_minvA.MemInvAo in MM;tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FPA)))).
      - exact ARGS.
      - exact REN.
      - exact FPC.
      - exact LL.
      - exact BY.
      - exact OB.
      - exact FRM. }
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    eapply after;try eassumption;exact (proj2 LL).
  Qed.
End Note.
