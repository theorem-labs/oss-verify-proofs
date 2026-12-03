(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Cells FP Arr Frame Mem RunConst Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA RTlsA SAUSpFrame LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmFrameKitSA ArmLocalKitSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StringCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SlotStringCallAU MessageStringAU CloseCountAU GzipOpenReportAU GzipOpenScopeAU GzipOpenReportWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module RT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module Calc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.
Module Walk := GzipOpenReportWalkAU.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
Section Measure.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pc ofs := (wz (addr! (AddrAUS.f_dsl_step+ofs))).
Definition close_strlen P (frame:GzipOpenReportAU.framing P) (vm:GzipOpenReportAU.vm_change P) :=
  StringCloseAU.strlen_closeNMS P HP AI frame vm
    ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell])
    ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell])
    ltac:(first [CoreCallsAU.operation_frame|CoreCallsAU.operation_cell]).
Context (F:actxA) (fb:Z) (R:footprint) (P:mem -> DState.dstate AsanCtrl.aptr zt zobj -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop).
Lemma pathname d s m c sv cl p a path
  ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q :
  GzipOpenReportAU.framing P -> GzipOpenReportAU.vm_change P -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  B.ablk fb (fb+1024) -> length sv=13%nat -> cells_size cl=16%nat -> LK.arm_slotA P HP AI F fb R d s m c sv 768 96 cl zeroes ->
  0<=p<2^64 -> MessageStringAU.string_data R m a path ->
  (forall mx u0 u1 u2 b6 b7 u3 u4 u5 u6,
    LK.arm_slotA P HP AI F fb R d s mx c sv 768 96 cl zeroes ->
    presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx ->
    (forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x) ->
    evtF psegsAUS R Q (MS (arm_regsSAU F fb (wz p) (pc 0x0798) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s11 (wz Walk.path_message)
      (wz (fb+768)) (wz (zlength path)) (wz (Z.b2z (0<?p))) (wz (sysm_nfds (zt_sys (DState.d_t d)))) b6 b7
      (wz (zlength path)) (wz (fb+768)) (wz (Z.b2z (0<?p))) s9 s10 s11 u3 u4 u5 u6) fr (wz AddrAUS.f_dsl_note) fc None mx (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (arm_regsSAU F fb x21 ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
    (wz a) (wz (fb+768)) s8 s9 s10 s11 t3 t4 t5 t6) fr (pc 0x0760) fc None m (seg_rom psegsAUS)).
Proof.
  intros frame vm ok stack fake saves size slot pointer data next.
  pose proof slot as (fp & mc & _). pose proof fp as (_ & _ & image & _).
  destruct (SlotStringCallAU.ready_with P F fb R d s m c a path ok stack fp mc data)
    as (sl & bytes & chars & pad & positive & limit & sh & win & runtime & rtsl & mi & lower & upper & shadow & mapped & apart & img & stackrange & str & sr).
  pose proof ok as (align & floor & room & bound & top & _). pose proof (@ATOP_lo rc).
  assert (wordsp:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply wa_unsigned;unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
  unfold arm_regsSAU. eapply Walk.pathname_length;try exact image.
  eapply evtF_cut;[eapply (Calc.strlen_run6aF_ok R);rewrite ?wordsp;first [eassumption|reflexivity]|].
  intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & -> & agree & clean & grow & mi').
  rewrite wordsp in agree,clean. replace (ret_pc (pc 0x076c)) with (pc 0x076c) by (apply bv_eq;vm_compute;reflexivity).
  rewrite length_map. destruct mc as (la & lbl & err & original). destruct (ArmFrameKitSA.arm_site_ofSA F fb ok fake) as (site & _).
  destruct (close_strlen P frame vm (arm_ctxA F fb) R d s m mx c la lbl err (ac_s1 F)
    site original (conj agree (conj clean (conj grow mi'))) ltac:(unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia)
    ltac:(cbn [arm_ctxA push_fkA ac_sp];unfold ARM_STACK_A,SAU_DS_FRAME in *;lia)
    ltac:(cbn [arm_ctxA push_fkA ac_sp];unfold SAU_DS_FRAME in *;lia)) as (mc' & preserve & mu & mono).
  assert (keep:forall x,ac_s1 F<=x<2^47 -> RT.rd_keep psegsAUS m mx x).
  { intros x hx. apply ArmNoteRetSA.rd_keep_eqNR;[|apply mono].
    apply mu. rewrite wa_unsigned by (unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
    cbn [outside]. rewrite shadow_of_div. unfold SHB,ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *. repeat split;Z.div_mod_to_equations;lia. }
  pose proof (GzipOpenScopeAU.keep P P F fb R R d d s s m mx c c sv 96 cl ok stack fake saves (or_introl eq_refl) size slot fp mc' preserve keep) as kept.
  eapply Walk.pathname_count;first [exact image|exact pointer|idtac]. eapply evtF_cut.
  - eapply (CloseCountAU.stat_nfds_roSA R image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (zt_sys (DState.d_t d))).
    all: destruct mc' as (la' & lbl' & er' & inv');unfold Inv.MemInvAo in inv';tauto.
  - intros ms' (v0 & v1 & v2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & v3 & v4 & v5 & v6 & ->).
    replace (ret_pc (pc 0x0778)) with (pc 0x0778) by (apply bv_eq;vm_compute;reflexivity).
    eapply Walk.pathname_note;try exact image. apply next;assumption.
Qed.
End Measure.
