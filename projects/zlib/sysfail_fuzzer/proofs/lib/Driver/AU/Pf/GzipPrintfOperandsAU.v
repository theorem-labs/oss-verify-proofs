(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Frame Cells RunConst Walk MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ShadowA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ASpPresSAU A_vop_libA KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfStaticAU GzipPrintfNoteAU ArmInputAU WordOperandA SeekOperandModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module V := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.

Definition next_byte (d : DS) (c : vmc) := sd_pc d (U_u8.u8_pc c).
Definition next_vm (c : vmc) := set_pc c (U_u8.u8_pc c).
Definition raw (d : DS) (c : vmc) := U_u8.u8_val c (to_bytes (d_prog d)).
Definition number (d : DS) (c : vmc) := U_u32.u32_val (next_vm c) (to_bytes (d_prog d)).
Definition next_word (d : DS) (c : vmc) := snd (V.u32DSA (next_byte d c)).
Definition after_word (d : DS) (c : vmc) := set_pc (next_vm c) (U_u32.u32_pc (next_vm c) (to_bytes (d_prog d))).

Section Read.
  Context {rc:runConstT}.
  Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (lo mid:list BvBase.byte) (sv:list word).
  Variables (ra t0 t1 t2 pv a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word).
  Variables (fr:bvmap 5 word) (fc:bv 32).
  Local Notation reg link t0 t1 t2 b0 b1 b2 b3 b4 b5 b6 b7 r6 r7 r8 r9 r10 :=
    (arm_regsSAU F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 b3 b4 b5 b6 b7
     r6 r7 r8 r9 r10 (wz (V_A F)) t3 t4 t5 t6).

  Definition ready ms := exists (r2 r3 r4 r5 r6 r7 : word) mx,
    ms=MS (reg (wz P.string_return) t0 t1 t2 (wz (V_A F)) (wz 255) r2 r3 r4 r5 r6 r7
           pv s7 (wz (raw d c)) (wz (number d c)) s10) fr (wz AddrAUS.f_dsl_cstr) fc None mx (seg_rom psegsAUS) /\
    state F FB R (next_word d c) s mx (after_word d c) lo mid sv /\
    0 <= raw d c < 256 /\ 0 <= number d c < 2^32 /\
    fst (V.u32DSA (next_byte d c)) = number d c /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    (invariant m -> invariant mx).

  Theorem read :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    state F FB R d s m c lo mid sv -> 0<zlength (d_prog d) ->
    evtF psegsAUS R ready (MS (reg ra t0 t1 t2 pv a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10)
      fr (wz P.lookup_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ok sp bk len (fp & mem0 & df & dk) live. apply P.read_class.
    unfold arm_regsSAU. eapply evtF_cut.
    { eapply (ArmInputAU.read_frame_writes false F FB R d s m c sv lo mid); eassumption. }
    intros ms (r1 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & m1 & -> & pc & rawb & mem1 & df1 & dk1 & mu1 & wm1 & pr1).
    cbn [ArmInputAU.cursor ArmInputAU.value] in *. fold (next_byte d c) in mem1. fold (next_vm c) in mem1.
    rewrite (MState.ret_pc_even P.byte_return) by (vm_compute; intuition congruence).
    eapply P.read_number. apply I.MemInvAc_iff in mem1 as (la & lb & er & mo).
    unfold arm_regsSAU.
    eapply (WordOperandA.open_call lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_cell) ltac:(operation_cell) _ F FB R (next_byte d c) s m1 (next_vm c) la lb er lo mid sv);
      [exact ok|exact sp|exact bk|exact fp|exact mo|exact live|exact len|exact df1|exact dk1|].
    intros mx link v1 v2 v3 v4 v5 v6 v7 mx_open dfx dkx prx mux wmx eq.
    rewrite (MState.ret_pc_even P.word_return) by (vm_compute; intuition congruence).
    eapply P.read_string. apply evtF_done. exists v2,v3,v4,v5,v6,v7,mx.
    split; [reflexivity|]. split.
    { split; [exact fp|]. split; [apply I.MemInvAc_iff; exists la,lb,er; exact mx_open|]. exact (conj dfx dkx). }
    split; [exact rawb|]. split.
    { pose proof mo as (_ & rel & wf & _). pose proof rel as (_ & _ & cc & _ & fe & _).
      pose proof (vw_cur _ wf) as cur.
      pose proof (U_u32.u32_bounds (mv_frame_end (next_vm c)) (to_bytes (d_prog d)) (mv_pc (next_vm c)) ltac:(lia)) as [bound _].
      exact bound. }
    split; [exact eq|]. split; [eapply ASpPresSAU.presFA_trans; eassumption|].
    intros old. eapply (GzipPrintfStaticAU.after_read F 48 m1 mx); [exact ok|exact sp|lia|exact mux|exact wmx|].
    eapply (GzipPrintfStaticAU.after_read F 16 m m1); [exact ok|exact sp|lia|exact mu1|exact wm1|exact old].
  Qed.
End Read.
