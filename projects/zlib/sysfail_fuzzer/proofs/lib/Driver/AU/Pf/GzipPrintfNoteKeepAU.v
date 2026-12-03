(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ZBridge Arr FP RunConst Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA SAUSpFrame RTlsA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralNoteAU LiteralDataAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPreservationAU GzipPrintfNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module N := SU_A48_note.

Definition address : Z := AddrAUS.d___str__113.
Definition return_address : Z := AddrAUS.f_dsl_step + 0x3d94.

Local Lemma literal : LiteralDataAU.literal_check address (removelast N.ZF_gz_printf48) = true.
Proof. vm_compute. reflexivity. Qed.

Section Call.
  Context {rc : runConstT}.
  Local Lemma literal_call : LiteralNoteAU.note_site_literal LR HP AI.
  Proof. exact CoreCallsAU.note_literal_call. Qed.

  Definition state F FB R d s m c lo mid sv :=
    fpA (arm_ctxA F FB) R /\ MemInvAc LR HP AI (arm_ctxA F FB) R d s m c /\
    dframeA F FB lo mid sv m /\ dfkA FB m.

  Definition post F FB R d m lo mid sv rcw s6 s7 s8 s9 s10 s11
      (r : unit * _) (s' : PStateA) R' ms' : Prop :=
    AFpZone.fpk (ac_L F) R R' /\
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (FR' : bvmap 5 word) (fc' : bv 32) m' c',
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR' (wz return_address) fc' None m' (seg_rom psegsAUS) /\ frm0 fc' /\
      state F FB R' (snd r) s' m' c' lo mid sv /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ mfSA 1 d (snd r) /\ (KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU m').

  Theorem note F FB R d0 x d s m c lo mid sv k w r e
      (rcw t0 t1 t2 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB + 1024) ->
    length sv = 13%nat -> state F FB R d s m c lo mid sv ->
    arm_roomA d0 -> mfSA 17 (sd_pc d0 x) d -> frm0 fc ->
    0 <= k < 9 -> 0 <= w <= GzPrintfArmS.ASTR_MAX ->
    -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
    ImplA.implMDA R (znote psa_so set_so_psa (N.ps48_line k w r e) d) s
      (post F FB R d m lo mid sv rcw s6 s7 s8 s9 s10 s11)
      (MS (arm_regsSAU F FB rcw (wz return_address) (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz (V_A F)) (wz address) (wz k) (wz w) (wz r) (wz e)
        a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK SP BK LS (FP & MC & DF & FK) ((PC0 & AN & OB0) & _) MF FRM K W RC ER.
    assert (K32 : 0 <= k < 2^32) by lia.
    assert (W32 : 0 <= w < 2^32) by (unfold GzPrintfArmS.ASTR_MAX in W; lia).
    pose proof (mf_out_bytesA _ _ _ MF) as OUT.
    change (d_out_bytes d0 <= d_out_bytes d <= d_out_bytes d0 + 239 * 17) in OUT.
    assert (ROOM : d_out_bytes d + 239 < 2^63) by
      (unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB0; lia).
    assert (PC : d_pc d <= d_fe d).
    { rewrite (mf_feA _ _ _ MF). exact (proj2 (mf_pcA _ _ _ MF)). }
    destruct (ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE & SM0 & SM3 & _).
    pose proof OK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (N.ps48_line_len k w r e) as LL.
    eapply ImplAKit.implMDA_mono.
    { unfold arm_regsSAU.
      eapply (literal_call (arm_ctxA F FB) R d s m c N.ZF_gz_printf48 (N.ps48_line k w r e)
        (N.ps48_args k w r e) address (ac_s1 F) []).
      - exact SITE.
      - exact FP.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A, SAU_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA.
        cbn [ac_sp]. unfold SAU_DS_FRAME in *. lia.
      - clear - A32 SP. unfold SAU_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SAU_DS_FRAME in *. lia.
      - split; [|split; vm_compute; reflexivity].
        eapply LiteralDataAU.literal_checked; [exact literal| | |].
        + destruct MC as (la & lb & er & MM). unfold A_minvA.MemInvAo in MM. tauto.
        + destruct MC as (la & lb & er & MM). apply (fun H : glob_shzSAU m => proj1 H).
          unfold A_minvA.MemInvAo in MM. tauto.
        + exact (proj1 (proj2 (proj2 (proj2 FP)))).
      - exact (N.ps48_args_static k w r e a6 a7 K32 W32 RC ER).
      - exact (N.ps48_renders_args k w r e K32 W32 RC ER).
      - exact (N.ps48_fp_calls_args k w r e).
      - exact LL.
      - exact (N.ps48_line_bytes k w r e).
      - exact ROOM.
      - exact FRM. }
    cbv beta. intros [u d'] s' R' ms' (KEEP & PO).
    assert (buffer : KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU (ms_mem ms')).
    { destruct PO as (v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 &
        f' & fc' & m' & -> & _ & _ & _ & _ & writes & mono & _).
      eapply (GzipPrintfPreservationAU.after_note F FB); eassumption. }
    pose proof (ArmNoteRetSA.arm_note_retSA LR HP AI) as RET.
    unfold ArmNoteRetStmtSA.arm_note_ret_stmtSA in RET.
    destruct (RET _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OK SP BK FP KEEP LS DF FK PO)
      as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
        & t3' & t4' & t5' & t6' & FR' & fc' & m' & REG & FRM' & ED & MC' & DF' & FK' & PRES & FP').
    cbn [fst snd] in ED, MC' |- *.
    assert (RETPC : ret_pc (wz return_address) = wz return_address) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RETPC in REG.
    unfold post. split; [exact KEEP|].
    exists (wz return_address), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7',
      t3', t4', t5', t6', FR', fc', m'. eexists.
    split; [exact REG|]. split; [exact FRM'|].
    split; [exact (conj FP' (conj MC' (conj DF' FK')))|]. split; [exact PRES|].
    split; [|now rewrite REG in buffer]. cbn [snd]. rewrite ED. apply ArmNoteRetSA.mf_vnoteA; [exact (proj2 LL)|lia|exact PC].
  Qed.
End Call.
